# Lean proofs: Action Ignites Mouse Spiking Time Asymmetry While Reversible Controls Reproduce Its Predictive Hierarchy

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mouse-spiking-time-asymmetry).

This folder proves in Lean 4, with Lean's mathematical library, selected mathematical results of Section 2 of the paper (Propositions 1, 2 and 3(b), the counterexamples that bound their scope, and the finite-lag and mixture counterexamples of the setup). Every theorem is proved outright: it uses only Lean's three standard axioms, and its hypotheses are exactly those in its statement. Proposition 3(a), which the paper cites as motivation, and Proposition 3(c) are not formalized, nor are the empirical results.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 37 distinct declarations across 38 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
