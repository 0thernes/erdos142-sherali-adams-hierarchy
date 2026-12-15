# Pillar 4: Shattering Sherali-Adams Upper Bounds on k-AP Hypergraphs: SA_4(H_3) <= 0.354668, Exact Zero-Residue SA_3(H_4) <= 49818634/91617835, and First Certified Windows for SA_5(H_3) and SA_4(H_4)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-14) · **Status:** *Not peer reviewed*
- **Licenses:** Code (`*.lean`, `*.py`, `*.cpp`) under **Apache-2.0** (`LICENSE`); manuscript and docs under **CC-BY-4.0** (`LICENSE-DOCS`).

## Executive Summary

Zero-Mathlib Lean 4.35.0 generalized k-AP Folner dual engine with depth-<=25 balanced binary-tree PatTrie.merge proving: SA_4(H_3) <= 4/11 (W=10); new global record SA_4(H_3) <= 1433356432890/4041408290909 ~= 0.354668 (W=12, slashing 43.65% of remaining gap vs 63/166); new global record SA_3(H_4) <= 49818634/91617835 ~= 0.543766 (W=12, exact 0 negative residue groups, slashing 59.47% of remaining gap vs 2589/4642); and world-first certified windows SA_5(H_3) in [12/43, 0.354668] and SA_4(H_4) in [63/136, 0.543766] via general all-(k,r) Rook-board lower bounds and round monotonicity.

## Deliverables

- **AMS-LaTeX White Paper:** `paper/main.pdf` (source: `paper/main.tex`, `paper/refs.bib`, arXiv bundle: `paper/arxiv_submission.tar.gz`)
- **Isolated Palomar Statement File:** `Challenge.lean` (6 targets in `SAHierarchy.Palomar`)
- **Complete Proof & Axiom Audit:** `Solution.lean`, `VerifyAxioms.lean`, `SAHierarchy/`, `comparator.json`, `formalization.yaml`
- **Verification Receipts:** `audit_artifacts/six_kernel_report.json`, `audit_artifacts/oracle_report.json`
- **Integrity & Release Docs:** `STATEMENT_FIDELITY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `CHECKSUMS.sha256`

## Verbatim Multi-Kernel Verification Summary

| Verification Stage | Status | Exit Code | Time (s) |
| :--- | :---: | :---: | :---: |
| 1. Primary Lean 4.35.0 kernel (lake build) | PASS | `0` | 0.31 |
| 1b. Verbatim #print axioms audit (lean VerifyAxioms.lean) | PASS | `0` | 0.81 |
| Axiom Policy Audit (<= [propext, Classical.choice, Quot.sound]) | PASS | `0` | 0.00 |
| Static Hygiene Scan | PASS | `0` | 0.00 |
| 2. leanchecker --fresh Solution | PASS | `0` | 123.49 |
| 3. leanchecker-paranoid --fresh Solution | PASS | `0` | 135.83 |
| 4. lean4lean --fresh Solution | N/A (4.35.0 module header) | `1` | 0.91 |
| 5a. leanexport Solution | PASS | `0` | 20.49 |
| 5b. con-leche --verified Solution.export | PASS | `0` | 68.45 |
| 6. con-ron --verified Solution.export | PASS | `0` | 39.84 |
| 7. nanoda_bin Solution.export | PASS | `0` | 117.25 |
| Challenge/Solution Exact Signature Match | PASS | `0` | 0.00 |
| Negative Tamper Test (False Bound Rejected) | PASS | `1` | 0.00 |

## Honest Boundary Notice

- **Erdos Problem #142 remains OPEN.** See `CLAIMS.md` and `LIMITATIONS.md` for full scope and verification boundaries.
- AI-assisted research and formalization disclosure is included in `LIMITATIONS.md` and the manuscript acknowledgments.
