# What to read

We derive Theorems 1.1 to 1.4 of the paper in Lean 4 from one input that Lean does not prove. The input is the alignment consequence of the paper's own multiscale estimate (26) of Section 4, for one box at the largest dyadic scale. The paper proves the estimate (26) in Sections 2 to 4, where it builds on the methods of Mishra and Senthilkumar. In Lean this input is the named proposition `AngularEstimate` in `Defs/Measurement.lean`, and it appears as the explicit hypothesis `h26` of Theorem 1.1. The statement of Theorem 1.1 is the named proposition `ThermalNeelOrder` in `Defs/Torus.lean`. Theorems 1.2, 1.3 and 1.4, and the last sentence of Theorem 1.1, take it as the explicit hypothesis `h11`.

Theorem 3.4 is derived from the pressure bound of Proposition 3.3 for `Q` and `-Q`, which is also not proved in Lean and is the explicit hypothesis `h33`. All the other theorems listed below have no such hypothesis. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`Defs/Gibbs.lean`: for a matrix `H` and an inverse temperature `β`, the Gibbs state `gibbs β H = exp(-βH) / Tr exp(-βH)`, the expectation `expect β H A`, the pressure, density matrices, and the relative entropy `relEntropy ρ γ = Tr(ρ log ρ - ρ log γ)`.

`Defs/Fock.lean`: the Hubbard model on a finite set of sites `Λ`.

- A mode is a pair `(x, σ)` of a site and a spin, with `0` for up and `1` for down. The basis of the Fock space is the set of all finite sets of modes. `ann` and `cre` are the annihilation and creation operators with the Jordan-Wigner signs. The theorems `sec_1_1_car_ann` and `sec_1_1_car_mixed` prove the anticommutation relations.
- `hubbard τ u` is the Hamiltonian `H_c(u)` with the hopping strengths `τ`. The sum over ordered pairs of sites counts each bond once, with both directions of the hop.
- `orderQ`, `orderP` and `orderC` are the order parameters `q_N`, `p_N` and `c_N`. As in the paper, `p_N(U, T)` and `c_N(U, T)` belong to the attractive model with the interaction `-U`. `pairCorr` is the pair correlation matrix.

`Defs/Spin.lean`: the spin operators on `(ℂ²)^{⊗Λ}`, the Heisenberg Hamiltonian `heisenberg J`, and the expectation `heisenbergOrder` of `N⁻² |∑ ε_x S_x|²`.

`Defs/Torus.lean`: the torus `(ℤ/Lℤ)^d`, nearest neighbours, the signs `ε_x`, the condition (1) on the hoppings (`NearUniform`), the bound `b_L` (`lowerBound`), and the statement of Theorem 1.1 for given constants (`ThermalNeelOrder`).

`Defs/Measurement.lean`: the product measurement of Section 2.3. Its law `measurementLaw` has the density `Tr(γ ∏ₓ (1 + 2 ε_x n_x · S_x))` with respect to the uniform measure on the directions `n_x`, and the recorded vector is `m_x = (3/2) n_x`.

## The input

For a fixed dimension `d`, `AngularEstimate d ε_d c_d U₀ L₀` requires `0 < ε_d ≤ 1/20` and `0 < c_d ≤ 1/14`. Take any even `L ≥ max(4, L₀)`, set `κ = d - 2.20`, and let `R` be the largest power of two that is at most `L`. Take `t, U > 0` with `U/t ≥ U₀`, any symmetric hopping pattern that satisfies (1), and `0 < T ≤ c_d t²/U`. For each such choice there must be nonnegative weights `w` on the torus with sum one, fixed before the spins are measured. With probability at least `1 - exp(-R^κ)`, all the averages `u(y) = ∑ₓ w(x - y) m_x` at lattice sites `y` have length at least `.065`, and any two of their unit directions are at Euclidean distance at most `.01`.

In the paper this follows from the estimate (26) for one box, `k = 1`, and from the definition of a regular box, with the normalized weights of the smooth kernel of width `R`. The hypothesis in Lean asks for less than the paper proves: some probability weights are enough, and only the averages at lattice points are used.

## Derived from this input

- **Theorem 1.1** (`thm_1_1`): `q_N(U, T) ≥ b_L`, with the same constants as in the hypothesis. This is the last step of Section 4: the mean of the recorded vectors has length at least `.06` on the event above, and its second moment is computed exactly.
- **Theorem 1.2** (`thm_1_2`), **Theorem 1.3** (`thm_1_3`) and **Theorem 1.4** (`thm_1_4`), from the statement of Theorem 1.1, with its constants.
- **Theorem 1.1, last sentence** (`thm_1_1_lower_limit`), from the statement of Theorem 1.1.

## Proved with no such input

- **Theorem 1.2, the identity and the eigenvalue** (`thm_1_2_identity`, `thm_1_2_eigenvalue`): `p_N = 2 q_N / 3` at every positive temperature, for every real `U` and all symmetric real hopping strengths on an even torus; and the pair correlation matrix has an eigenvalue of at least `2 N q_N / 3`.
- **Theorem 1.3, the identity** (`thm_1_3_identity`): `c_N = 4 q_N / 3` in the same generality.
- **The strong-coupling limit** (`sec_5_strong_coupling`): fix `J, T > 0` and real symmetric weights `w` with zero diagonal, on any finite set of sites. Put `t = J / r` and `U = J / r²`, and take the hopping strengths `t w_{xy}`. As `r ↓ 0`, the order parameter of the Hubbard model at the temperature `T` tends to the order parameter of the Heisenberg antiferromagnet with the couplings `4 J w_{xy}²`.
- **The partial particle-hole transformation** (`sec_5_shiba`) and **half filling** (`sec_1_1_half_filling`).
- **Equation (3) and inequality (4)** (`eq_3`, `eq_3_nonneg`, `eq_4`).
- **Lemma 2.1** (`lemma_2_1`, `lemma_2_1_cosh`, `lemma_2_1_average`): the inequalities (5) and (7) and the equation (6), for any Hermitian matrix `H`.
- **Lemma 2.2, part (1)** (`lemma_2_2_1`): the local charge bound (8), with a constant that depends only on the dimension.
- **The product measurement** (`sec_4_law_probability`, `sec_4_second_moment`): its law is a probability measure, and the second moment of the mean recorded vector is the staggered spin correlation over distinct sites plus `9 / (4N)`.
- **The numbers `b_L`** tend to `.0036` (`sec_1_2_lower_bound_limit`), and **`q_N` is real** (`sec_1_1_order_real`).

## Derived from Proposition 3.3

- **Theorem 3.4** (`thm_3_4`): given the pressure bound of Proposition 3.3 for `Q` and `-Q`, with a common error term `M B`, Lean derives the current bound by Gibbs duality.

## Not formalized

The estimate (26) and its multiscale induction; Lemma 2.2, part (2); Theorems 2.3 and 2.4; Lemmas 3.1 and 3.2; Proposition 3.3; Theorem 3.5; Lemma 4.1; and Appendix A.

## Where a Lean proof takes another route

- **Lemma 2.1.** The paper uses the data-processing inequality and the joint convexity of the relative entropy. Lean writes the traces in eigenbases of `γ` and of `A γ A`, so that the inequality compares two finite sums of logarithms. It moves every argument along a straight segment and compares the derivatives of the two sums by completing a square in each matrix entry. Klein's inequality then gives a bound relative to any positive definite reference state. The tilted state as the reference gives (5). The averaged state as the common reference, and integration over the family, give (7).
- **Theorems 1.2 and 1.3, spin-rotation invariance.** The paper uses that the Gibbs state is invariant under spin rotations. Lean uses that it commutes with the total spin, so the expectation of every commutator with the total spin vanishes. This gives equal second moments of the three components.
- **The strong-coupling limit.** The paper conjugates the Hamiltonian by two unitaries and compares exponentials by Duhamel's formula. Lean computes the limit of the resolvent and then uses the continuity of the functional calculus.
- **The effective Hamiltonian.** Lean computes it directly from two hops that start and end in the singly occupied subspace, by the anticommutation relations.
- **Lemma 2.2, part (1).** The paper uses the subadditivity of the entropy for a product of two Fock spaces. Lean resets the two modes of every site of `V`, one after the other, by channels with two Kraus operators each. Such a channel lowers the entropy by at most `log 2`.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 25 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. This check leaves the explicit hypotheses above in place.

`leanchecker` replayed the compiled library. All seven checks of the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32. Both NanoDa runs reported a printing error for the axiom list and no type-checking errors. We verified the axiom list directly in Lean and in the export.

`lake comparator` accepted all 25 statements in standard and `--paranoid` modes with NanoDa 0.4.32. The second run used the same challenge and solution exports as the first. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
