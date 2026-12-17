-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Order
public import ThermalHubbard.Defs.Measurement
public import ThermalHubbard.Defs.Torus
public import ThermalHubbard.Proofs.Car
public import ThermalHubbard.Proofs.CurrentBound
public import ThermalHubbard.Proofs.Deductions
public import ThermalHubbard.Proofs.LocalCharge
public import ThermalHubbard.Proofs.Macroscopic
public import ThermalHubbard.Proofs.MeasurementLaw
public import ThermalHubbard.Proofs.StrongCoupling
public import ThermalHubbard.Proofs.Tilt
public import ThermalHubbard.Proofs.Cosh
public import ThermalHubbard.Proofs.GibbsBounds
public import ThermalHubbard.Proofs.Sandwich
public import ThermalHubbard.Proofs.TorusFacts

/-!
# The formalized results

Each theorem states one result or one displayed step of the paper, named by its number there.

The multiscale estimate (26) of Section 4 of the paper is NOT proved here. Its consequence at the
largest scale is the definition `AngularEstimate` in `Defs/Measurement.lean`. Theorem 1.1 is derived from
it in `thm_1_1`, which takes it as the explicit hypothesis `h26`. The statement of Theorem 1.1 is the
definition `ThermalNeelOrder` in `Defs/Torus.lean`. The theorems `thm_1_1_lower_limit`, `thm_1_2`,
`thm_1_3` and `thm_1_4` take it as the explicit hypothesis `h11`. The theorem `thm_3_4` takes the bound of
Proposition 3.3 as the explicit hypothesis `h33`. All other theorems in this file have no such
hypothesis.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix Filter Topology MeasureTheory
open scoped ComplexOrder

/-! ## Section 1: the model -/

section Fock

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Section 1.1: the canonical anticommutation relation `c_k c_l + c_l c_k = 0`. -/
theorem sec_1_1_car_ann (k l : Mode Λ) : ann k * ann l + ann l * ann k = 0 :=
  sec_1_1_car_ann_proof k l

/-- Section 1.1: the canonical anticommutation relation `c_k c_l† + c_l† c_k = δ_{kl}`. -/
theorem sec_1_1_car_mixed (k l : Mode Λ) :
    ann k * cre l + cre l * ann k = if k = l then 1 else 0 :=
  sec_1_1_car_mixed_proof k l

end Fock

section Torus

variable {d L : ℕ} [NeZero L]

/-- Section 1.1: half filling. In the symmetric Gibbs state `⟨n_x⟩ = 1` at every site, for both
signs of the interaction `u`. -/
theorem sec_1_1_half_filling (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (u T : ℝ) (hT : 0 < T) (x : Torus d L) :
    expect T⁻¹ (hubbard (onBonds τ) u) (siteNum x) = 1 :=
  sec_1_1_half_filling_proof hL τ hτ u T hT x

/-- Section 1.1: the order parameter `q_N(U, T)` is a real number. -/
theorem sec_1_1_order_real (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) :
    (orderQ stagger (onBonds τ) U T).im = 0 :=
  sec_1_1_order_real_proof τ hτ U T

end Torus

/-- Section 1.2: the numerical lower bound `b_L` tends to `.0036`. -/
theorem sec_1_2_lower_bound_limit (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (lowerBound d) atTop (𝓝 0.0036) :=
  sec_1_2_lower_bound_limit_proof d hd

/-! ## Section 2: Gibbs duality and the Gibbs tilt inequality -/

section Tilt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equation (3): the relative entropy to the Gibbs state is `β` times the excess free energy. -/
theorem eq_3 [Nonempty n] (β : ℝ) (hβ : 0 < β) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hρ : IsDensity ρ) :
    β⁻¹ * relEntropy ρ (gibbs β H) =
      ((ρ * H).trace.re - β⁻¹ * entropy ρ)
        - ((gibbs β H * H).trace.re - β⁻¹ * entropy (gibbs β H)) :=
  eq_3_proof β hβ H ρ hH hρ

/-- The relative entropy of a density matrix to a Gibbs state is nonnegative (the Gibbs variational
principle). -/
theorem eq_3_nonneg [Nonempty n] (β : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hρ : IsDensity ρ) : 0 ≤ relEntropy ρ (gibbs β H) :=
  eq_3_nonneg_proof β H ρ hH hρ

/-- Inequality (4), Gibbs variational duality:
`Tr(ρ V) ≤ β⁻¹ D(ρ‖γ) + P_β(V) - P_β(0)`, where `P_β(V)` is the pressure of `H - V`. -/
theorem eq_4 [Nonempty n] (β : ℝ) (hβ : 0 < β) (H V ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hV : V.IsHermitian) (hρ : IsDensity ρ) :
    (ρ * V).trace.re ≤
      β⁻¹ * relEntropy ρ (gibbs β H) + pressure β (H - V) - pressure β H :=
  eq_4_proof β hβ H V ρ hH hV hρ

/-- Lemma 2.1 (Gibbs tilt inequality), inequality (5). Here `Z_A = Tr(γ A²)` and
`ρ_A = Z_A⁻¹ A γ A`. -/
theorem lemma_2_1 [Nonempty n] (β : ℝ) (hβ : 0 < β) (H A : Matrix n n ℂ) (hH : H.IsHermitian)
    (hA : A.PosDef) (Z : ℝ) (hZ : Z = (gibbs β H * A ^ 2).trace.re) :
    0 < Z ∧ IsDensity ((Z : ℂ)⁻¹ • (A * gibbs β H * A)) ∧
    β⁻¹ * relEntropy ((Z : ℂ)⁻¹ • (A * gibbs β H * A)) (gibbs β H) ≤
      -(1 / (2 * Z)) * (gibbs β H * ⁅A, ⁅A, H⁆⁆).trace.re
        + 1 / (β * Z) * (gibbs β H * (A ^ 2 * matLog ((Z : ℂ)⁻¹ • A ^ 2))).trace.re :=
  lemma_2_1_proof β hβ H A hH hA Z hZ

/-- Lemma 2.1, equation (6): the commutator term for `A = exp(K/2)`. Here
`cosh(½ ad_K) H = ½ (exp(K/2) H exp(-K/2) + exp(-K/2) H exp(K/2))`. -/
theorem lemma_2_1_cosh [Nonempty n] (β : ℝ) (H K A : Matrix n n ℂ) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hA : A = NormedSpace.exp ((1 / 2 : ℂ) • K))
    (Z : ℝ) (hZ : Z = (gibbs β H * A ^ 2).trace.re) :
    -(1 / (2 * Z)) * (gibbs β H * ⁅A, ⁅A, H⁆⁆).trace.re =
      (((Z : ℂ)⁻¹ • (A * gibbs β H * A)) *
        (H - (1 / 2 : ℂ) • (A * H * NormedSpace.exp (-(1 / 2 : ℂ) • K)
          + NormedSpace.exp (-(1 / 2 : ℂ) • K) * H * A))).trace.re :=
  lemma_2_1_cosh_proof β H K A hH hK hA Z hZ

/-- Lemma 2.1, inequality (7): the averaged form, for a measurable and uniformly bounded family
of positive definite operators indexed by a probability space. -/
theorem lemma_2_1_average [Nonempty n] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (β : ℝ) (hβ : 0 < β) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (A : Ω → Matrix n n ℂ) (hA : ∀ ω, (A ω).PosDef) (hmeas : ∀ i j, Measurable fun ω => A ω i j)
    (hbound : ∃ C : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C)
    (Z : ℝ) (hZ : Z = ∫ ω, (gibbs β H * A ω ^ 2).trace.re ∂μ)
    (ρ : Matrix n n ℂ)
    (hρ : ρ = (Z : ℂ)⁻¹ • Matrix.of fun i j => ∫ ω, (A ω * gibbs β H * A ω) i j ∂μ) :
    0 < Z ∧ IsDensity ρ ∧
    β⁻¹ * relEntropy ρ (gibbs β H) ≤
      -(1 / (2 * Z)) * ∫ ω, (gibbs β H * ⁅A ω, ⁅A ω, H⁆⁆).trace.re ∂μ
        + 1 / (β * Z) *
          ∫ ω, (gibbs β H * (A ω ^ 2 * matLog ((Z : ℂ)⁻¹ • A ω ^ 2))).trace.re ∂μ :=
  lemma_2_1_average_proof μ β hβ H hH A hA hmeas hbound Z hZ ρ hρ

end Tilt

/-- Lemma 2.2, part (1), inequality (8): the local charge bound. The constant `C` depends only on the
dimension. Here `J = t² / U`. -/
theorem lemma_2_2_1 (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L →
    ∀ (ε t U β : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 ≤ ε → ε ≤ 1 / 20 → 0 < t → 0 < U →
      NearUniform ε t τ → 1 ≤ β * (t ^ 2 / U) →
      ∀ ρ : FockOp (Torus d L), IsDensity ρ → ∀ V : Finset (Torus d L),
        U / 4 * ∑ x ∈ V, (ρ * defect x).trace.re ≤
          β⁻¹ * relEntropy ρ (gibbs β (hubbard (onBonds τ) U)) + C * (t ^ 2 / U) * V.card :=
  lemma_2_2_1_proof d

/-! ## Section 3: the step from the pressure bound to the current bound -/

/-- Theorem 3.4, derived from the pressure bound of Proposition 3.3 (`h33`), which is not proved here.
The bound is assumed for the operator `Q` and for `-Q`. In the paper
`B = h R^(-A-1) + h² W_*(R)`, and `F = β⁻¹ D(ρ‖γ)`. -/
theorem thm_3_4 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (β τ h M B : ℝ) (hβ : 0 < β)
    (hτ : 0 < τ) (hh : 0 < h) (H Q ρ : Matrix n n ℂ) (hH : H.IsHermitian) (hQ : Q.IsHermitian)
    (hρ : IsDensity ρ)
    (h33 : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Real.log ((partitionFn β (H - ((s * h / τ : ℝ) : ℂ) • Q)).re / (partitionFn β H).re) ≤
        β / τ * (M * B)) :
    h * |(ρ * Q).trace.re| ≤ τ * (β⁻¹ * relEntropy ρ (gibbs β H)) + M * B :=
  thm_3_4_proof β τ h M B hβ hτ hh H Q ρ hH hQ hρ h33

/-! ## Section 4: from the estimate at the largest scale to Theorem 1.1 -/

section Measurement

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Section 2.3: the law of the product measurement is a probability measure. -/
theorem sec_4_law_probability (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ) (H : FockOp Λ)
    (hH : H.IsHermitian) : IsProbabilityMeasure (measurementLaw ε β H) :=
  sec_4_law_probability_proof ε hε β H hH

/-- Section 4, macroscopic order: the second moment of the mean recorded vector, as one summed
identity. The sum over distinct sites contains the staggered spin correlations. The last term comes
from the equal sites, because every recorded vector has length `3/2`. -/
theorem sec_4_second_moment [Nonempty Λ] (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ)
    (H : FockOp Λ) (hH : H.IsHermitian) :
    ∫ n, ‖(Fintype.card Λ : ℝ)⁻¹ • ∑ x, recorded n x‖ ^ 2 ∂(measurementLaw ε β H) =
      ((Fintype.card Λ : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y ∈ Finset.univ.erase x,
        ε x * ε y * (expect β H (∑ a : Fin 3, spinOp x a * spinOp y a)).re
      + 9 / (4 * Fintype.card Λ) :=
  sec_4_second_moment_proof ε hε β H hH

end Measurement

/-- **Theorem 1.1** (thermal Néel order), derived from the estimate (26) of Section 4 at the largest
scale (`h26`), which is not proved here. The constants are the same. -/
theorem thm_1_1 {d : ℕ} {εd cd U₀ : ℝ} {L₀ : ℕ} (h26 : AngularEstimate d εd cd U₀ L₀) :
    ThermalNeelOrder d εd cd U₀ L₀ :=
  thm_1_1_proof h26

/-- Theorem 1.1, last sentence, given the main bound of Theorem 1.1 (`h11`): along even sides the
lower limit of `q_N(U, T)` is at least `.0036`, uniformly in the parameters. -/
theorem thm_1_1_lower_limit {d : ℕ} (hd : 3 ≤ d) {εd cd U₀ : ℝ} {L₀ : ℕ}
    (h11 : ThermalNeelOrder d εd cd U₀ L₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L →
      ∀ (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 < t → 0 < U → NearUniform εd t τ →
        U₀ ≤ U / t → 0 < T → T ≤ cd * t ^ 2 / U →
          0.0036 - δ ≤ (orderQ stagger (onBonds τ) U T).re :=
  thm_1_1_lower_limit_proof hd h11 δ hδ

/-! ## Section 5: the attractive model -/

section Attractive

variable {d L : ℕ} [NeZero L]

/-- Section 5: the partial particle-hole (Shiba) transformation. There is a unitary `W` that fixes
every `c_{x↑}`, sends `c_{x↓}` to `ε_x c_{x↓}†`, and satisfies `W H_c(U) W* = H_c(-U) + (U/2) N` for
every symmetric real hopping on the bonds and every `U`. -/
theorem sec_5_shiba (hL : Even L) :
    ∃ W : FockOp (Torus d L), W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      (∀ x, W * ann (x, 0) * Wᴴ = ann (x, 0)) ∧
      (∀ x, W * ann (x, 1) * Wᴴ = (stagger x : ℂ) • cre (x, 1)) ∧
      ∀ (τ : Torus d L → Torus d L → ℝ), (∀ x y, τ x y = τ y x) → ∀ U : ℝ,
        W * hubbard (onBonds τ) U * Wᴴ =
          hubbard (onBonds τ) (-U) + ((U / 2 * (L : ℝ) ^ d : ℝ) : ℂ) • 1 :=
  sec_5_shiba_proof hL

/-- Theorem 1.2, the identity `p_N(U, T) = 2 q_N(U, T) / 3`, at every positive temperature and for
all symmetric real hopping strengths. -/
theorem thm_1_2_identity (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (hT : 0 < T) :
    orderP (onBonds τ) U T = 2 * orderQ stagger (onBonds τ) U T / 3 :=
  thm_1_2_identity_proof hL τ hτ U T hT

/-- Theorem 1.2, the eigenvalue bound with no hypothesis on the order: the pair correlation matrix
is Hermitian, and it has an eigenvalue that is at least `2 N q_N(U, T) / 3`. -/
theorem thm_1_2_eigenvalue (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (hT : 0 < T) :
    ∃ hM : (pairCorr (onBonds τ) (-U) T).IsHermitian, ∃ i,
      2 * (L : ℝ) ^ d * (orderQ stagger (onBonds τ) U T).re / 3 ≤ hM.eigenvalues i :=
  thm_1_2_eigenvalue_proof hL τ hτ U T hT

/-- Theorem 1.3, the identity `c_N(U, T) = 4 q_N(U, T) / 3`, at every positive temperature and for
all symmetric real hopping strengths. -/
theorem thm_1_3_identity (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (hT : 0 < T) :
    orderC stagger (onBonds τ) U T = 4 * orderQ stagger (onBonds τ) U T / 3 :=
  thm_1_3_identity_proof hL τ hτ U T hT

/-- **Theorem 1.2** (thermal pair order), given Theorem 1.1 (`h11`): the pair correlation matrix of
the attractive model has an eigenvalue that is at least `2 N b_L / 3`. -/
theorem thm_1_2 {εd cd U₀ : ℝ} {L₀ : ℕ} (h11 : ThermalNeelOrder d εd cd U₀ L₀)
    (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L) (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ)
    (ht : 0 < t) (hU : 0 < U) (hτ : NearUniform εd t τ) (hUt : U₀ ≤ U / t)
    (hT : 0 < T) (hT' : T ≤ cd * t ^ 2 / U) :
    ∃ hM : (pairCorr (onBonds τ) (-U) T).IsHermitian, ∃ i,
      2 * (L : ℝ) ^ d * lowerBound d L / 3 ≤ hM.eigenvalues i :=
  thm_1_2_proof h11 hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT'

/-- **Theorem 1.3** (staggered charge order), given Theorem 1.1 (`h11`): `c_N(U, T) ≥ 4 b_L / 3`. -/
theorem thm_1_3 {εd cd U₀ : ℝ} {L₀ : ℕ} (h11 : ThermalNeelOrder d εd cd U₀ L₀)
    (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L) (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ)
    (ht : 0 < t) (hU : 0 < U) (hτ : NearUniform εd t τ) (hUt : U₀ ≤ U / t)
    (hT : 0 < T) (hT' : T ≤ cd * t ^ 2 / U) :
    ((4 * lowerBound d L / 3 : ℝ) : ℂ) ≤ orderC stagger (onBonds τ) U T :=
  thm_1_3_proof h11 hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT'

end Attractive

/-! ## Section 5: the strong-coupling limit and the Heisenberg antiferromagnet -/

/-- Section 5, the strong-coupling limit at fixed volume and fixed temperature. Put `t = J / r` and
`U = J / r²`, so that `t² / U = J` and `t / U = r`. With the hopping strengths `t w_{xy}`, the order
parameter of the Hubbard model tends, as `r ↓ 0`, to the order parameter of the Heisenberg
antiferromagnet with the couplings `4 J w_{xy}²`. The lattice is any finite set of sites. -/
theorem sec_5_strong_coupling {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (ε : Λ → ℝ)
    (w : Λ → Λ → ℝ) (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x, w x x = 0)
    (J T : ℝ) (hJ : 0 < J) (hT : 0 < T) :
    Tendsto (fun r : ℝ => orderQ ε (fun x y => J / r * w x y) (J / r ^ 2) T) (𝓝[>] 0)
      (𝓝 (heisenbergOrder ε (fun x y => 4 * J * w x y ^ 2) T)) :=
  sec_5_strong_coupling_proof ε w hw hw0 J T hJ hT

/-- **Theorem 1.4** (nonuniform Heisenberg antiferromagnet), given Theorem 1.1 (`h11`), with the same
constants `ε_d`, `c_d` and `L₀`. -/
theorem thm_1_4 {d L : ℕ} [NeZero L] {εd cd U₀ : ℝ} {L₀ : ℕ}
    (h11 : ThermalNeelOrder d εd cd U₀ L₀) (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L)
    (J₀ T : ℝ) (J : Torus d L → Torus d L → ℝ) (hJ₀ : 0 < J₀) (hJ : NearUniform εd J₀ J)
    (hT : 0 < T) (hT' : T ≤ cd * J₀ / 4) :
    (lowerBound d L : ℂ) ≤ heisenbergOrder stagger (onBonds J) T :=
  thm_1_4_proof h11 hL hL4 hL₀ J₀ T J hJ₀ hJ hT hT'

end ThermalHubbard
