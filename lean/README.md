<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mouse-spiking-time-asymmetry/
<!-- LIVE-LINKS-END -->

# Lean proofs: Action Ignites Mouse Spiking Time Asymmetry While Reversible Controls Reproduce Its Predictive Hierarchy

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mouse-spiking-time-asymmetry).

This folder proves in Lean 4, with Lean's mathematical library, the mathematical results of Section 2 of the paper: Propositions 1, 2, 3(b) and 3(c), the counterexamples that bound their scope, and the finite-lag and mixture counterexamples of the setup. Every theorem uses only Lean's three standard axioms, with no result of the literature assumed. For Proposition 1(c), Lean proves reversal equivariance of separate endpoint centering for the three-bin, two-dimensional fit with ridge I/4 (the general statement takes equivariance as a premise), and the pooled-mean calculation assumes the fit is unchanged when all residual signs are reversed. Proposition 3(a), a known theorem that the paper cites as motivation and does not use, is not formalized, nor are the empirical results.

The one file with open proofs is `Challenge.lean`. It repeats the definitions and states the theorems for an independent check with `lake comparator`.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 56 distinct declarations across 57 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To compare the statements with the library, run in the same folder

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config comparator.json

   It checks that the library proves exactly the statements of `Challenge.lean`, with the three standard axioms only. It ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
