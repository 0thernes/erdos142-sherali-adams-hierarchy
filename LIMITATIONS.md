# Honest Verification Boundaries and Limitations — Pillar 4 (`04_SA3_and_BoundedDiff`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Peer Review Status:** *Not peer reviewed.*

## Technical Boundaries

- All 6 Palomar targets are completely unconditional in Lean 4.35.0; the upper endpoints of `SA_5(H_3)` and `SA_4(H_4)` are inherited via round monotonicity from our `SA_4(H_3)` and `SA_3(H_4)` world records (solving dedicated round-5 H_3 and round-4 H_4 duals directly remains open).
- Fixed-round Sherali-Adams values remain strictly positive (`>= rookNum(k,r)/rookD(k,r) > 0`); Erdos Problem #142 itself remains open.
- The [historical report](audit_artifacts/six_kernel_report.json) records three Lean tool invocations and three separate external checkers. The additional `lean4lean` invocation failed with an incompatible header. No successful check is inferred from that failure.
- The historical tamper test checked only for a nonzero status. The current control proves the true comparison and then requires the precise diagnostic for its false reversal. This checks the environment and the chosen arithmetic example. It does not establish equivalence of all statements.
- The upper endpoints at levels five for triples and four for four-term progressions use monotonicity. Direct duals for those higher levels are separate questions.

## AI assistance

Large language models assisted with mathematical research, Lean source, verification scripts and manuscript preparation. This repository records the checks and their limitations. It has not undergone independent peer review.
