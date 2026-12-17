# Lean proofs: simultaneous Galois images from rank three to spin and octonions

The papers' links are on the [front page of this repository](https://github.com/david44hello/paper_classical-spin-big-image).

This folder proves in Lean 4, with Lean's mathematical library, the group-theoretic, combinatorial and algebraic steps of the proofs in four companion papers, listed in [WHAT_TO_READ.md](WHAT_TO_READ.md). In Paper A: Lemma 1.1 on irreducibility over normal subgroups with solvable quotient; the unipotent-order step of Section 1.3 and the closing inequality of Lemma 1.2; the scaling invariance (2.1) of the normalized polynomial; the ratio bound, the simultaneous-product theorem for profinite groups and the perfect-prosolvable step of Sections 4.6–4.7; and the adjoint trace (6.2), its multiplicity tables and the central-lift step of Sections 6.3 and 6.5. In Paper B: the subset-sum, progression and pairing steps in the proof of Proposition 2.2. In Paper C: the octonion norm and trace normalization of Section 1.5. In Paper D: the central-lift step of Section 2.7, the weight cube and Weyl-group generation of Section 3.2, and the dimension count of Section 4.1. Each is a general theorem with the papers' hypotheses. The papers' theorems themselves are not formalized: they concern compatible systems of Galois representations, automorphic attachment and integral reductive groups, which this project does not formalize. No cited result is assumed as an axiom.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 20 distinct declarations across 20 mapped rows (22 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
