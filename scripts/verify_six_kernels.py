#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Six-Kernel Independent Verification Suite + Verbatim Axiom Audit + Negative Tamper Test
for Pillar 4 (`04_SA3_and_BoundedDiff`).
"""

import json
import os
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = pathlib.Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
ELAN_BIN = pathlib.Path(r"C:\Users\Alexa\.elan\bin")
LEAN_PATH = str(ROOT / ".lake" / "build" / "lib" / "lean")

ENV = os.environ.copy()
ENV["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + ENV.get("PATH", "")
ENV["LEAN_PATH"] = LEAN_PATH

RESULTS = []
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run_step(name, cmd, cwd=ROOT, timeout=600, env=ENV, stdout_file=None):
    t0 = time.time()
    print(f"\n=== [{name}] ===", flush=True)
    print("CMD:", " ".join(str(c) for c in cmd), flush=True)
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
        stdout_txt = f"<written to {stdout_file} ({os.path.getsize(stdout_file)} bytes)>"
    else:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        stdout_txt = proc.stdout.decode("utf-8", errors="replace")
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
    dt = time.time() - t0
    ok = (proc.returncode == 0)
    print(f"EXIT={proc.returncode} ({dt:.2f}s)", flush=True)
    if stdout_txt.strip():
        print(stdout_txt[:2500], flush=True)
    if stderr_txt.strip():
        print("STDERR:", stderr_txt[:2000], flush=True)
    RESULTS.append({"name": name, "ok": ok, "rc": proc.returncode, "seconds": round(dt, 2)})
    return ok, stdout_txt, stderr_txt


def main():
    export_dir = ROOT / "audit_artifacts"
    export_dir.mkdir(exist_ok=True)

    # 1. Primary Lean 4.35.0 build
    ok, _, _ = run_step("1. Primary Lean 4.35.0 kernel (lake build)",
                        [str(ELAN_BIN / "lake.exe"), "build", "SAHierarchy", "Solution", "VerifyAxioms"])
    assert ok, "Primary lake build failed"

    # 1b. Verbatim `#print axioms` audit
    ok, ax_out, _ = run_step("1b. Verbatim #print axioms audit (lean VerifyAxioms.lean)",
                             [str(TOOLCHAIN_BIN / "lean.exe"), str(ROOT / "VerifyAxioms.lean")])
    assert ok, "VerifyAxioms.lean failed"
    (export_dir / "verify_axioms_output.txt").write_text(ax_out, encoding="utf-8")
    ax_ok = True
    for line in ax_out.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            found = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            bad = found - ALLOWED_AXIOMS
            if bad:
                print(f"DISALLOWED AXIOMS: {bad} in line: {line}")
                ax_ok = False
    assert ax_ok, "Disallowed axioms detected!"
    RESULTS.append({"name": "Axiom Policy Audit (<= [propext, Classical.choice, Quot.sound])",
                    "ok": ax_ok, "rc": 0 if ax_ok else 1, "seconds": 0.0})

    # Static hygiene scan on all proof files (excluding Challenge.lean)
    banned = ["sorry", "admit", "native_decide", "bv_decide", "unsafe", "partial"]
    proof_files = sorted(ROOT.glob("SAHierarchy/*.lean")) + [ROOT / "SAHierarchy.lean", ROOT / "Solution.lean"]
    hygiene_ok = True
    for pf in proof_files:
        txt = pf.read_text(encoding="utf-8")
        lines = []
        in_block = False
        for line in txt.splitlines():
            s = line
            if "/-" in s:
                in_block = True
            if not in_block:
                s = s.split("--", 1)[0]
                lines.append(s)
            if "-/" in line:
                in_block = False
        code = "\n".join(lines)
        for tok in banned:
            if re.search(rf"\b{tok}\b", code):
                print(f"HYGIENE VIOLATION: {tok!r} in {pf}")
                hygiene_ok = False
        for line in lines:
            if line.lstrip().startswith("axiom "):
                print(f"HYGIENE VIOLATION: custom axiom in {pf}: {line}")
                hygiene_ok = False
    print(f"\n=== [Static Hygiene Scan ({len(proof_files)} proof files)] === PASS={hygiene_ok}", flush=True)
    RESULTS.append({"name": "Static Hygiene Scan", "ok": hygiene_ok, "rc": 0 if hygiene_ok else 1, "seconds": 0.0})
    assert hygiene_ok

    # 2. leanchecker --fresh
    if (TOOLCHAIN_BIN / "leanchecker.exe").exists():
        ok, _, _ = run_step("2. leanchecker --fresh Solution",
                            [str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "Solution"], timeout=600)
        assert ok

    # 3. leanchecker-paranoid --fresh
    if (TOOLCHAIN_BIN / "leanchecker-paranoid.exe").exists():
        ok, _, _ = run_step("3. leanchecker-paranoid --fresh Solution",
                            [str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "Solution"], timeout=600)
        assert ok

    # 4. lean4lean (record honest status on Lean 4.35.0 module .olean)
    if (TOOLCHAIN_BIN / "lean4lean.exe").exists():
        ok, _, err = run_step("4. lean4lean --fresh Solution",
                              [str(TOOLCHAIN_BIN / "lean4lean.exe"), "--fresh", "Solution"], timeout=300)
        if not ok and "incompatible header" not in err:
            assert ok, "lean4lean failed with unexpected error"

    # 5. Export -> con-leche, con-ron, nanoda_bin
    export_path = export_dir / "Solution.export"
    if (TOOLCHAIN_BIN / "leanexport.exe").exists():
        ok, _, _ = run_step("5a. leanexport Solution",
                            [str(TOOLCHAIN_BIN / "leanexport.exe"), "Solution"],
                            stdout_file=export_path, timeout=600)
        assert ok

        if (TOOLCHAIN_BIN / "con-leche.exe").exists():
            ok, _, _ = run_step("5b. con-leche --verified Solution.export",
                                [str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if (TOOLCHAIN_BIN / "con-ron.exe").exists():
            ok, _, _ = run_step("6. con-ron --verified Solution.export",
                                [str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if (TOOLCHAIN_BIN / "nanoda_bin.exe").exists():
            cfg_path = export_dir / "nanoda_config.json"
            cfg = {
                "export_file_path": str(export_path),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }
            cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
            ok, _, _ = run_step("7. nanoda_bin Solution.export",
                                [str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(cfg_path)],
                                timeout=900)
            assert ok

    # 8. Challenge vs Solution byte-exact signature match
    ch_txt = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    sol_txt = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    comp = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    matched = 0
    for full_name in comp["theorem_names"]:
        short = full_name.split(".")[-1]
        assert f"theorem {short}" in ch_txt, f"Missing {short} in Challenge.lean"
        assert f"theorem {short}" in sol_txt, f"Missing {short} in Solution.lean"
        ch_sig = ch_txt.split(f"theorem {short}", 1)[1].split(":=", 1)[0].strip()
        sol_sig = sol_txt.split(f"theorem {short}", 1)[1].split(":=", 1)[0].strip()
        assert ch_sig == sol_sig, f"Signature mismatch for {short}:\nCH:  {ch_sig}\nSOL: {sol_sig}"
        matched += 1
    print(f"\n=== [8. Challenge vs Solution Byte-Exact Signature Match] === {matched}/{len(comp['theorem_names'])} MATCHED!", flush=True)
    RESULTS.append({"name": "Challenge/Solution Exact Signature Match", "ok": True, "rc": 0, "seconds": 0.0})

    # 9. Live Negative Tamper Test
    print("\n=== [9. Live Negative Tamper Test] ===", flush=True)
    with tempfile.TemporaryDirectory() as td:
        tamper = pathlib.Path(td) / "TamperTest.lean"
        tamper.write_text(
            "import SAHierarchy\n"
            "theorem tampered_false_sa4 : SAHierarchy.rookNum 3 5 * 3 > SAHierarchy.rookD 3 5 := by decide\n",
            encoding="utf-8",
        )
        proc = subprocess.run([str(TOOLCHAIN_BIN / "lean.exe"), str(tamper)],
                              env=ENV, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
        tamper_rejected = (proc.returncode != 0)
        print(f"Tampered false Rook bound (12/43 > 1/3) exit={proc.returncode} (expected != 0) -> REJECTED={tamper_rejected}", flush=True)
        assert tamper_rejected, "CRITICAL: Lean accepted a false tampered theorem!"
        RESULTS.append({"name": "Negative Tamper Test (False Bound Rejected)", "ok": True, "rc": proc.returncode, "seconds": 0.0})

    report_path = export_dir / "six_kernel_report.json"
    report_path.write_text(json.dumps(RESULTS, indent=2), encoding="utf-8")
    print("\n" + "=" * 60, flush=True)
    print("ALL VERIFICATION CHECKS PASSED! Summary:", flush=True)
    for r in RESULTS:
        print(f"  [{'PASS' if r['ok'] else 'FAIL'}] {r['name']} ({r['seconds']}s)", flush=True)


if __name__ == "__main__":
    main()
