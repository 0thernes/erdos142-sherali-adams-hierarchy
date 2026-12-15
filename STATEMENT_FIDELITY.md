# Statement Fidelity Audit — Pillar 4 (`04_SA3_and_BoundedDiff`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** 1.0.0 (2026-12-14)
- **Lean Toolchain:** Lean `4.35.0` (zero Mathlib, `autoImplicit = false`, Palomar `module` headers)

## Isolated Palomar Specification

All 6 headline theorems are declared in the zero-import file `Challenge.lean`
using completely self-contained definitions (no external imports, no implicit axioms,
no division-by-zero junk values, no empty-set vacuity) and proved byte-for-byte with
matching type signatures in `Solution.lean`.

| # | Fully Qualified Target Name | Signature Match | Axiom Boundary |
| :---: | :--- | :--- | :--- |
| 1 | `SAHierarchy.Palomar.sa4_H3_upper_4_over_11` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 2 | `SAHierarchy.Palomar.sa4_H3_world_record_W12` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 3 | `SAHierarchy.Palomar.sa5_H3_first_certified_window` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 4 | `SAHierarchy.Palomar.sa3_H4_world_record_W12` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 5 | `SAHierarchy.Palomar.sa4_H4_first_certified_window` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 6 | `SAHierarchy.Palomar.sa_world_records_strict_separation` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |

## Anti-Loophole Checklist

- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, `partial`, `unsafe`, or custom `axiom` declarations in any proof file (intentional `by sorry` appears exclusively in the isolated problem statement file `Challenge.lean`).
- Exact signature parity between `Challenge.lean` and `Solution.lean` is checked automatically by `scripts/verify_six_kernels.py` (`6/6` PASS).
- Live negative tamper test (mutating a theorem statement to a false bound and verifying Lean kernel rejection) is executed on every audit run (PASS).
