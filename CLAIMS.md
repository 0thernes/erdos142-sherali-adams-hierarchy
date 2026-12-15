# Claims Ledger — Pillar 4 (`04_SA3_and_BoundedDiff`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Status:** *Not peer reviewed.* Preprint + machine-checked formalization (`v1.0.0`, 2026-12-14).
- **Global Benchmark Matrix Rows Addressed:** M27, M33

## A. Machine-Checked Lean 4.35.0 Kernel Theorems (Zero Mathlib)

- `sa4_H3_upper_4_over_11`: unconditional `SA_4(H_3) <= 4/11 ~= 0.363636` (W=10, 116 templates, [2,3,5,7]).
- `sa4_H3_world_record_W12`: unconditional `SA_4(H_3) <= 1433356432890 / 4041408290909 ~= 0.354668` (W=12, 212 templates, [2,3,5,7,11], -43.65% remaining gap).
- `sa5_H3_first_certified_window`: world-first certified window `[12/43, 1433356432890/4041408290909]` for `SA_5(H_3)` via `rook_sa_lower_all_k_r 3 5` and round monotonicity.
- `sa3_H4_world_record_W12`: unconditional exact zero-residue (`neg_groups = 0`) record `SA_3(H_4) <= 49818634 / 91617835 ~= 0.543766` (W=12, 200 templates, [2,3,5,7,11], -59.47% remaining gap).
- `sa4_H4_first_certified_window`: world-first certified window `[63/136, 49818634/91617835]` for `SA_4(H_4)` via `rook_sa_lower_all_k_r 4 4` and round monotonicity.
- `sa_world_records_strict_separation`: pure-kernel (0 axioms) strict rational inequalities beating `63/166`, `952/2475`, `2589/4642`, plus exact Rook values `12/43` and `63/136`.

## B. Independent Exact Computational Certificates and Oracle Checks

- `scripts/oracle_verify.py` (`audit_artifacts/oracle_report.json`, `audit_artifacts/cert_summary.json`): independent Python exact rational reconstruction of all three Folner dual certificates, zero-residue verification of `sa3_h4_W12`, and exact Rook recurrence checks (4/4 PASS).

## C. Explicit Non-Claims (Open Problems)

- **Erdos Problem #142 remains OPEN.** Nothing in this package claims an asymptotic formula for integer `r_k(N)`.
- No external peer review, journal acceptance, or unissued DOI is claimed.
