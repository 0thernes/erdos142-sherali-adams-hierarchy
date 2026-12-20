# Offline Replication Guide — Pillar 4 (`04_SA3_and_BoundedDiff`)

All formal proofs and papers build 100% offline with zero Mathlib download required.

## Prerequisites

- Lean `4.35.0` toolchain (`lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`)
- Python 3.11+ (stdlib only)
- Tectonic (`tectonic.exe`) or standard TeX Live / AMS-LaTeX for compiling `paper/main.tex`

## Step-by-Step Verification

### 1. Build Lean 4.35.0 Library and Audit Axioms

```powershell
lake build
lean VerifyAxioms.lean
```

Expected: `0` errors, `0` warnings; every target in `VerifyAxioms.lean` depends strictly
on a subset of `[propext, Classical.choice, Quot.sound]`.

### 2. Full Multi-Kernel Audit, Signature Check, and Live Negative Tamper Test

```powershell
python -u scripts/verify_six_kernels.py
```

Writes `audit_artifacts/six_kernel_report.json`. Note that bundled `lean4lean` reports
`incompatible header` on Lean 4.35.0 `module` `.olean` files (`N/A`); all five other
independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`,
`con-ron --verified`, `nanoda_bin`) must exit `0`.

### 3. Independent Exact Python Oracle

```powershell
python -u scripts/oracle_verify.py
```

Writes `audit_artifacts/oracle_report.json`.

### Recompile AMS-LaTeX White Paper

```powershell
cd paper
tectonic --keep-intermediates --keep-logs main.tex
```

### Verify Cryptographic Checksums

```powershell
Get-Content CHECKSUMS.sha256 | ForEach-Object {
  $h, $f = $_ -split '  ', 2
  $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath $f).Hash.ToLower()
  if ($actual -ne $h) { throw "MISMATCH: $f" }
}
```

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!CHECKSUMS.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u CHECKSUMS.sha256 -
```

The comparison includes every tracked file except `CHECKSUMS.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance.
