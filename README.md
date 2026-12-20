# Certified Round-3, Round-4, and Round-5 Sherali–Adams Hierarchy Bounds for 3-AP and 4-AP Hypergraphs in Zero-Mathlib Lean 4

## Verify the Lean dependencies

Five comparator targets use `propext`, `Quot.sound` and `Classical.choice`. The strict-separation theorem uses no axioms.

Run these commands from the repository root with Lean 4.35.0 and Python 3.11 or later.

```sh
lake build
python3 -B scripts/test_dependencies.py
python3 -B scripts/check_dependencies.py
```

The [checker](scripts/check_dependencies.py) requires one exact report for each of 6 declarations in [VerifyAxioms.lean](VerifyAxioms.lean), including the 6 targets in [comparator.json](comparator.json). It fails on a missing or repeated report, a changed dependency set or a failed Lean process. This checks dependencies of these named declarations. Statement comparison and the mathematical interpretation of the hypotheses require separate review.

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub](https://github.com/0thernes)
- **Release Version:** `v1.0.0` (Zenodo DOI [`10.5281/zenodo.25225189`](https://doi.org/10.5281/zenodo.25225189) · SWHID `swh:1:snp:1c504cb94b704f21389b7f7863ca70778e4a46e6`) · **Status:** *Not peer reviewed*
- **License:** **Apache-2.0** (`LICENSE` governs the entire repository snapshot, including code, documentation, and included manuscript files).

## Scope & Selected Palomar Targets (`comparator.json`, 6 declarations)

All six selected declarations in `Challenge.lean` / `Solution.lean` are proved unconditionally in zero-Mathlib Lean `4.35.0` for symmetric round-`r` Sherali–Adams LP relaxations (`SARoundSymFeasible k r N D y`) of the `k`-term arithmetic progression hypergraph on `[0, N)`, using a generalized Følner dual verifier (`PatTrie.merge`) and exact Rook-board primal feasible pseudo-distributions (`rookY`):

1. `sa4_H3_upper_4_over_11`: Asymptotic upper bound `SA_4(H_3) ≤ 4/11 ≈ 0.363636` (window width `W = 10`).
2. `sa4_H3_world_record_W12`: Asymptotic upper bound `SA_4(H_3) ≤ 1433356432890 / 4041408290909 ≈ 0.354668` (window width `W = 12`).
3. `sa5_H3_first_certified_window`: Two-sided certified asymptotic window `SA_5(H_3) ∈ [12/43, 1433356432890 / 4041408290909]` (`≈ [0.279070, 0.354668]`), combining the exact Rook-board primal feasible construction for every `N` with round monotonicity.
4. `sa3_H4_world_record_W12`: Asymptotic upper bound `SA_3(H_4) ≤ 49818634 / 91617835 ≈ 0.543766` (window width `W = 12`, exact zero negative residue groups).
5. `sa4_H4_first_certified_window`: Two-sided certified asymptotic window `SA_4(H_4) ∈ [63/136, 49818634 / 91617835]` (`≈ [0.463235, 0.543766]`).
6. `sa_world_records_strict_separation`: Exact integer inequalities verifying strict numerical ordering `1433356432890 / 4041408290909 < 4/11 < 63/166`, `49818634 / 91617835 < 2589/4642`, and the Rook-board ratios `12/43` and `63/136`.

*(Numerical comparisons against `63/166` and `2589/4642` refer to prior rational dual baselines within the author's `erdos-142-atlas` Sherali–Adams benchmarks; `sa_world_records_strict_separation` certifies the exact arithmetic inequalities.)*

## Verification Summary (Local Self-Assessment)

- **Lean 4.35.0 & Multi-Kernel Self-Assessment:** Verified locally with primary Lean `4.35.0` (`lake build`), two Lean checker modes (`leanchecker --fresh`, `leanchecker-paranoid --fresh`), three independent external kernel implementations (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`; bundled `lean4lean` N/A on Lean `4.35.0` `module` `.olean` files), exact Challenge/Solution kernel constant parity, negative tamper rejection, and an exact Python oracle (`audit_artifacts/`).
- **Axioms:** `sa_world_records_strict_separation` depends on zero axioms; the five Sherali–Adams hierarchy theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Honest Boundary Notice

- **Erdős Problem #142 remains OPEN.** This repository is an unrefereed research formalization produced with disclosed AI assistance under human direction. See `CLAIMS.md` and `LIMITATIONS.md`.
