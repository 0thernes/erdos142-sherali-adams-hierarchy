# Statement Fidelity Audit — Pillar 4 (`04_SA3_and_BoundedDiff`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** 1.0.0 (2026-12-14)
- **Lean Toolchain:** Lean `4.35.0` (zero Mathlib, `autoImplicit = false`, Palomar `module` headers)

## What is compared

`Challenge.lean` declares the target statements with placeholder proofs. `Solution.lean` supplies proof terms. The local script compares each listed theorem header through the text preceding the first `:=`, after trimming outer whitespace. This is a textual regression check for the current syntax. It does not compare the definitions used by the two files or prove equivalence of elaborated statements.

| # | Fully Qualified Target Name | Signature Match | Axiom Boundary |
| :---: | :--- | :--- | :--- |
| 1 | `SAHierarchy.Palomar.sa4_H3_upper_4_over_11` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `SAHierarchy.Palomar.sa4_H3_world_record_W12` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `SAHierarchy.Palomar.sa5_H3_first_certified_window` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `SAHierarchy.Palomar.sa3_H4_world_record_W12` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `SAHierarchy.Palomar.sa4_H4_first_certified_window` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `SAHierarchy.Palomar.sa_world_records_strict_separation` | Matching header text | No axioms |

## Reproducible checks

* [Dependency audit](scripts/check_dependencies.py) compares exact names and axiom sets in the live output from Lean.
* [Source screen and paired comparisons](scripts/verify_six_kernels.py) examine proof files and run two short examples. The lexical screen is a diagnostic aid. The kernel checks remain essential.
* [Tests](scripts/test_replay.py) reject missing tools, invalid proposition text, unexpected diagnostics and false positives from a stale success record.
