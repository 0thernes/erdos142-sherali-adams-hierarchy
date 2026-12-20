#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Recheck Solution using the repository toolchain. The filename is historical."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import check_dependencies as deps

ROOT = Path(__file__).resolve().parents[1]
MODULE = "SAHierarchy"
FALSE = "SAHierarchy.rookNum 3 5 * 3 > SAHierarchy.rookD 3 5"
TRUE = FALSE.replace(" > ", " ≤ ")
OUT = ROOT / ".lake" / "verification"


def check_rejection(process):
    # In Lean 4.35.0 the diagnostic location, message and rejected proposition
    # distinguish the intended proof failure from import and elaboration errors.
    message = " ".join(process.stdout.split())
    match = re.fullmatch(
        r"<stdin>:2:[0-9]+: error: Tactic `decide` proved that the proposition "
        + re.escape(FALSE) + " is false", message
    )
    if process.returncode != 1 or process.stderr.strip() or not match:
        raise RuntimeError(f"unexpected negative control result: {process!r}")


def check_controls():
    for claim in (TRUE, FALSE):
        p = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            input=f"import {MODULE}\nexample : {claim} := by decide\n",
            encoding="utf-8", cwd=ROOT, capture_output=True, timeout=300,
        )
        if claim == TRUE:
            if p.returncode or p.stdout.strip() or p.stderr.strip():
                raise RuntimeError(f"positive control failed: {p!r}")
        else:
            check_rejection(p)
    print("Positive comparison proved. Lean rejected the reversed comparison as false.", flush=True)


def code_only(s):
    """Screen these proof sources, accounting for nested comments and strings."""
    result = []
    depth = i = 0
    quoted = False
    while i < len(s):
        if quoted:
            if s[i] == "\\":
                i += 2
                continue
            if s[i] == '"':
                quoted = False
        elif s.startswith("/-", i):
            depth += 1
            result.append(" ")
            i += 2
            continue
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        elif not depth and s.startswith("--", i):
            end = s.find("\n", i)
            i = end if end >= 0 else len(s)
            continue
        elif not depth and s[i] == '"':
            quoted = True
            result.append(" ")
        elif not depth or s[i] == "\n":
            result.append(s[i])
        i += 1
    if quoted or depth:
        raise ValueError("unterminated string or comment")
    return "".join(result)


def header(source, name):
    # This is a textual regression test for these named declarations.
    # It neither resolves local definitions nor compares kernel expressions.
    start, = re.finditer(r"(?m)^theorem " + re.escape(name) + r"\b", source)
    part = source[start.start():]
    sig, sep, _ = part.partition(":=")
    if not sep or re.search(r"\n(?:theorem|def|end)\b", sig):
        raise ValueError(f"cannot locate the header for {name}")
    return sig.strip()


def check_sources():
    proof = [ROOT / "Solution.lean", ROOT / (MODULE + ".lean"), *(ROOT / MODULE).rglob("*.lean")]
    for filename in proof:
        code = code_only(filename.read_text(encoding="utf-8"))
        bad = re.search(r"\b(sorry|admit|native_decide|bv_decide|unsafe|partial|axiom)\b", code)
        if bad:
            raise ValueError(f"{filename.name} contains {bad[0]}")
    challenge, solution = ((ROOT / name).read_text(encoding="utf-8")
                           for name in ["Challenge.lean", "Solution.lean"])
    for target in deps.TARGETS:
        name = target.rsplit(".", 1)[1]
        if header(challenge, name) != header(solution, name):
            raise ValueError(f"header mismatch for {target}")
    print(f"Screened {len(proof)} proof files and matched {len(deps.TARGETS)} textual headers.")


def replay(mode, extra):
    OUT.mkdir(parents=True, exist_ok=True)
    record = OUT / "replay.json"
    steps = []
    result = {"mode": mode, "request_lean4lean": extra, "passed": False, "steps": steps}

    def save():
        record.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    def run(name, command, **kwargs):
        result["current"] = name
        save()
        print("Running", name, flush=True)
        subprocess.run(command, cwd=ROOT, timeout=3600, check=True, **kwargs)
        steps.append(name)

    def lake(name, *args, **kwargs):
        run(name, ["lake", "env", name, *args], **kwargs)

    save()
    result["current"] = "source checks"
    save()
    check_sources()
    steps.append("source checks")
    run("lake build", ["lake", "build"])
    run("exact dependencies", [sys.executable, "-B", "scripts/check_dependencies.py"])
    result["current"] = "paired controls"
    save()
    check_controls()
    steps.append("paired controls")
    for module in (MODULE, "Solution"):
        run("leanchecker " + module, ["lake", "env", "leanchecker", "--fresh", module])
    if mode == "extended":
        lake("leanchecker-paranoid", "--fresh", "Solution")
        with tempfile.TemporaryDirectory(dir=OUT) as tmp:
            path = Path(tmp) / "Solution.export"
            with path.open("wb") as stream:
                lake("leanexport", "Solution", stdout=stream)
            if not path.stat().st_size:
                raise ValueError("empty export")
            with path.open("rb") as stream:
                result["export_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
            for checker in ("con-leche", "con-ron"):
                lake(checker, "--verified", str(path))
            config = json.loads((ROOT / "audit_artifacts/nanoda_config.json").read_text(encoding="utf-8"))
            if (config.get("unpermitted_axiom_hard_error") is not True
                    or sorted(config["permitted_axioms"]) != sorted(deps.PERMITTED)
                    or config.get("use_stdin") is not False):
                raise ValueError("unexpected NanoDa policy")
            config["export_file_path"] = str(path)
            cfg = Path(tmp) / "nanoda.json"
            cfg.write_text(json.dumps(config), encoding="utf-8")
            lake("nanoda_bin", str(cfg))
    if extra:
        lake("lean4lean", "--fresh", "Solution")
    result.update(passed=True, current=None)
    save()
    print(f"{mode} replay passed. See .lake/verification/replay.json for the steps run.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="run Lean checks without external checkers")
    parser.add_argument("--lean4lean", action="store_true", help="also require lean4lean to succeed")
    args = parser.parse_args()
    replay("core" if args.core else "extended", args.lean4lean)
