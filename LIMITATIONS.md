# Honest Verification Boundaries and Limitations — Pillar 4 (`04_SA3_and_BoundedDiff`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Peer Review Status:** *Not peer reviewed.*

## Technical Boundaries

- All 6 Palomar targets are completely unconditional in Lean 4.35.0; the upper endpoints of `SA_5(H_3)` and `SA_4(H_4)` are inherited via round monotonicity from our `SA_4(H_3)` and `SA_3(H_4)` world records (solving dedicated round-5 H_3 and round-4 H_4 duals directly remains open).
- Fixed-round Sherali-Adams values remain strictly positive (`>= rookNum(k,r)/rookD(k,r) > 0`); Erdos Problem #142 itself remains open.
- Bundled `lean4lean` fails with `incompatible header` on Lean 4.35.0 `module` `.olean` files and is reported honestly as `N/A`; all five other independent kernel verifiers pass.

## AI-Assistance Disclosure

Large language models assisted in proof engineering, computational verification scripting,
Lean 4 coding, and AMS-LaTeX typesetting. Every formal Lean theorem was checked by the
Lean 4.35.0 kernel and four additional independent kernel verifiers (`leanchecker`,
`leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`),
and independently cross-checked by exact computational oracle scripts.
