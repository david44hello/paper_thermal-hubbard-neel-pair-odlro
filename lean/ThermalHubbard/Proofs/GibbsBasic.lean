-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import ThermalHubbard.Defs.Gibbs

/-!
# Basic facts about Gibbs states
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem gibbsWeight_isHermitian (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbsWeight β H).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, hH.eq]
  simp

theorem gibbsWeight_posDef (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbsWeight β H).PosDef := by
  have hhalf : gibbsWeight β H = (gibbsWeight (β / 2) H)ᴴ * gibbsWeight (β / 2) H := by
    rw [(gibbsWeight_isHermitian (β / 2) hH).eq, gibbsWeight, gibbsWeight,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [hhalf]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp _))

theorem partitionFn_pos [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < partitionFn β H :=
  (gibbsWeight_posDef β hH).trace_pos

theorem partitionFn_ne_zero [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    partitionFn β H ≠ 0 :=
  (partitionFn_pos β hH).ne'

theorem trace_gibbs [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbs β H).trace = 1 := by
  rw [gibbs, trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (partitionFn_ne_zero β hH)

theorem gibbs_isHermitian (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbs β H).IsHermitian := by
  have hZ : star (partitionFn β H) = partitionFn β H := by
    rw [partitionFn, ← trace_conjTranspose, (gibbsWeight_isHermitian β hH).eq]
  rw [Matrix.IsHermitian, gibbs, conjTranspose_smul, (gibbsWeight_isHermitian β hH).eq, star_inv₀, hZ]

theorem gibbs_commute (β : ℝ) {H S : Matrix n n ℂ} (h : Commute H S) : Commute (gibbs β H) S := by
  open scoped Matrix.Norms.Operator in
  exact (Commute.exp_left (h.smul_left _)).smul_left _

theorem gibbsWeight_conj (β : ℝ) (H W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) :
    gibbsWeight β (W * H * Wᴴ) = W * gibbsWeight β H * Wᴴ := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hW
  have hunit : IsUnit W := ⟨⟨W, Wᴴ, hW, hW'⟩, rfl⟩
  rw [gibbsWeight, gibbsWeight, ← hinv, ← Matrix.exp_conj W _ hunit]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem gibbsWeight_add_smul_one (β : ℝ) (H : Matrix n n ℂ) (c : ℂ) :
    gibbsWeight β (H + c • 1) = Complex.exp (-β * c) • gibbsWeight β H := by
  have hexp : NormedSpace.exp (((-β : ℝ) : ℂ) • c • (1 : Matrix n n ℂ))
      = Complex.exp (-β * c) • 1 := by
    rw [smul_smul, smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    push_cast
    rfl
  rw [gibbsWeight, smul_add, Matrix.exp_add_of_commute, hexp, Matrix.mul_smul, Matrix.mul_one,
    gibbsWeight]
  rw [smul_smul]
  exact (Commute.one_right _).smul_right _

theorem gibbs_conj (β : ℝ) (H W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) :
    gibbs β (W * H * Wᴴ) = W * gibbs β H * Wᴴ := by
  have hZ : partitionFn β (W * H * Wᴴ) = partitionFn β H := by
    rw [partitionFn, gibbsWeight_conj β H W hW hW', Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, hW', Matrix.mul_one, partitionFn]
  rw [gibbs, hZ, gibbsWeight_conj β H W hW hW', gibbs, Matrix.mul_smul, Matrix.smul_mul]

theorem gibbs_add_smul_one (β : ℝ) (H : Matrix n n ℂ) (c : ℂ) :
    gibbs β (H + c • 1) = gibbs β H := by
  have hc : Complex.exp (-β * c) ≠ 0 := Complex.exp_ne_zero _
  rw [gibbs, gibbs, partitionFn, gibbsWeight_add_smul_one, trace_smul, smul_smul, partitionFn]
  congr 1
  rw [smul_eq_mul, mul_inv]
  field_simp

/-- Expectations are transported by a unitary that conjugates `H` to `H'` up to a constant. -/
theorem expect_conj (β : ℝ) {H H' W : Matrix n n ℂ} (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) {c : ℂ}
    (h : W * H * Wᴴ = H' + c • 1) (A : Matrix n n ℂ) :
    expect β H' (W * A * Wᴴ) = expect β H A := by
  have hg : gibbs β H' = W * gibbs β H * Wᴴ := by
    rw [← gibbs_conj β H W hW hW', h, gibbs_add_smul_one]
  rw [expect, hg, expect]
  calc (W * gibbs β H * Wᴴ * (W * A * Wᴴ)).trace
      = (W * (gibbs β H * (Wᴴ * W) * A) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (gibbs β H * A).trace := by
        rw [hW', Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]

theorem expect_add (β : ℝ) (H A B : Matrix n n ℂ) :
    expect β H (A + B) = expect β H A + expect β H B := by
  simp only [expect, Matrix.mul_add, trace_add]

theorem expect_sub (β : ℝ) (H A B : Matrix n n ℂ) :
    expect β H (A - B) = expect β H A - expect β H B := by
  simp only [expect, Matrix.mul_sub, trace_sub]

theorem expect_smul (β : ℝ) (H : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    expect β H (c • A) = c * expect β H A := by
  simp only [expect, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem expect_sum (β : ℝ) (H : Matrix n n ℂ) {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    expect β H (∑ i ∈ s, f i) = ∑ i ∈ s, expect β H (f i) := by
  simp only [expect, Matrix.mul_sum, trace_sum]

theorem expect_one [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    expect β H 1 = 1 := by
  rw [expect, Matrix.mul_one, trace_gibbs β hH]

theorem expect_conjTranspose (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    expect β H Aᴴ = star (expect β H A) := by
  rw [expect, expect, ← trace_conjTranspose, conjTranspose_mul, (gibbs_isHermitian β hH).eq,
    trace_mul_comm]

/-- The expectation of a commutator with a symmetry of `H` vanishes. -/
theorem expect_commutator (β : ℝ) {H S : Matrix n n ℂ} (h : Commute H S) (X : Matrix n n ℂ) :
    expect β H (S * X - X * S) = 0 := by
  have hc : gibbs β H * S = S * gibbs β H := (gibbs_commute β h).eq
  rw [expect, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, sub_self]

end ThermalHubbard
