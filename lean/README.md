# Lean proofs: thermal order in the half-filled Hubbard model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_thermal-hubbard-neel-pair-odlro).

We derive Theorems 1.1 to 1.4 in Lean 4 from one input that Lean does not prove: the alignment consequence of the multiscale estimate (26) of Section 4 of the paper, for one box at the largest dyadic scale. It is an explicit hypothesis of Theorem 1.1. Theorems 1.2, 1.3 and 1.4 take the statement of Theorem 1.1 as their hypothesis.

With no such hypothesis, Lean proves:

- **Theorems 1.2 and 1.3, the identities:** `p_N = 2 q_N / 3` and `c_N = 4 q_N / 3` at every positive temperature, for all symmetric real hopping strengths on an even torus; and the pair correlation matrix has an eigenvalue of at least `2 N q_N / 3`.
- **The strong-coupling limit:** at fixed volume and temperature, the order parameter of the Hubbard model tends to that of the spin-1/2 Heisenberg antiferromagnet.
- **Lemma 2.1**, the Gibbs tilt inequality, with its averaged form, and **part (1) of Lemma 2.2**, the local charge bound.
- Half filling, the partial particle-hole transformation, Gibbs variational duality, and the second moment of the product measurement.

What is proved, what is taken as given, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 25 mapped rows (10 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
