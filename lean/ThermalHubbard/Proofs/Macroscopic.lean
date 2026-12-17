-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.Deductions
public import ThermalHubbard.Proofs.MeasurementLaw

/-!
# Macroscopic order: Theorem 1.1 from the estimate at the largest scale
-/

@[expose] public section

namespace ThermalHubbard

open Matrix MeasureTheory
open scoped ComplexOrder

section

variable {d L : ℕ} [NeZero L]

/-- The averages with probability weights have the same mean over the torus as the vectors. -/
theorem macro_sum_smoothed (w : Torus d L → ℝ) (hw : ∑ x, w x = 1) (n : Torus d L → Sphere) :
    ∑ y, smoothed w n y = ∑ x, recorded n x := by
  simp only [smoothed]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∑ y, w (x - y) = ∑ y, w y := Equiv.sum_comp (Equiv.subLeft x) w
  rw [← Finset.sum_smul, h, hw, one_smul]

/-- If all averages are aligned, then the mean of the recorded vectors has length at least `.06`. -/
theorem macro_mean_of_aligned (w : Torus d L → ℝ) (hw : ∑ x, w x = 1) {n : Torus d L → Sphere}
    (hn : n ∈ AlignedEvent w) :
    0.06 ≤ ‖(Fintype.card (Torus d L) : ℝ)⁻¹ • ∑ x, recorded n x‖ := by
  obtain ⟨hlen, hdir⟩ := hn
  set u := smoothed w n with hu
  have hpos : ∀ y, 0 < ‖u y‖ := fun y => lt_of_lt_of_le (by norm_num) (hlen y)
  set v : Torus d L → Space := fun y => ‖u y‖⁻¹ • u y with hv
  have hunit : ∀ y, ‖v y‖ = 1 := fun y => by
    rw [hv]
    simp only [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hpos y).ne'
  have hinner : ∀ y, 0.06 ≤ inner ℝ (v 0) (u y) := by
    intro y
    have h1 : inner ℝ (v 0) (u y) = ‖u y‖ * inner ℝ (v 0) (v y) := by
      have : u y = ‖u y‖ • v y := by
        rw [hv]
        simp only [smul_smul, mul_inv_cancel₀ (hpos y).ne', one_smul]
      conv_lhs => rw [this]
      rw [inner_smul_right]
    have h2 : ‖v 0 - v y‖ ≤ 0.01 := hdir 0 y
    have h3 := norm_sub_sq_real (v 0) (v y)
    rw [hunit, hunit] at h3
    have h4 : ‖v 0 - v y‖ ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : (0.9 : ℝ) < 0.99995 := by norm_num
    have h6 : 0.99995 ≤ inner ℝ (v 0) (v y) := by
      norm_num at h4 ⊢
      linarith
    rw [h1]
    nlinarith [hlen y]
  have hN : (0 : ℝ) < Fintype.card (Torus d L) := by exact_mod_cast Fintype.card_pos
  have hsum : 0.06 * (Fintype.card (Torus d L) : ℝ) ≤ inner ℝ (v 0) (∑ x, recorded n x) := by
    rw [← macro_sum_smoothed w hw n, inner_sum]
    calc 0.06 * (Fintype.card (Torus d L) : ℝ) = ∑ _y : Torus d L, (0.06 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hinner y
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (v 0) (∑ x, recorded n x))
  rw [hunit, one_mul] at hcs
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, ← div_eq_inv_mul, le_div_iff₀ hN]
  exact hsum.trans hcs

end

theorem macro_expect_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (β : ℝ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    0 ≤ (expect β H (A * A)).re := by
  have hZ := partitionFn_pos β hH
  have hg : (gibbs β H).PosSemidef :=
    (gibbsWeight_posDef β hH).posSemidef.smul (inv_nonneg.mpr hZ.le)
  have h := (hg.conjTranspose_mul_mul_same A).trace_nonneg
  rw [hA.eq, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc] at h
  exact (Complex.le_def.mp h).1

theorem thm_1_1_proof {d : ℕ} {εd cd U₀ : ℝ} {L₀ : ℕ} (h26 : AngularEstimate d εd cd U₀ L₀) :
    ThermalNeelOrder d εd cd U₀ L₀ := by
  refine ⟨h26.1, h26.2.1, fun L _ hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT' => ?_⟩
  obtain ⟨w, -, hw1, hprob⟩ := h26.2.2 L hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT'
  have hH := hubbard_isHermitian (onBonds τ) (torus_onBonds_symm hτ.1) U
  set μ := measurementLaw stagger T⁻¹ (hubbard (onBonds τ) U) with hμ
  have : IsProbabilityMeasure μ :=
    sec_4_law_probability_proof stagger torus_stagger_sign T⁻¹ _ hH
  have hmoment := sec_4_second_moment_proof stagger torus_stagger_sign T⁻¹ _ hH
  set e := Real.exp (-((2 : ℝ) ^ Nat.log 2 L) ^ ((d : ℝ) - 2.20)) with he
  set g : (Torus d L → Sphere) → ℝ :=
    fun n => ‖(Fintype.card (Torus d L) : ℝ)⁻¹ • ∑ x, recorded n x‖ ^ 2 with hg
  have hcont : Continuous g := by
    have hrec : ∀ x : Torus d L, Continuous fun n : Torus d L → Sphere => recorded n x := fun x =>
      (continuous_subtype_val.comp (continuous_apply x)).const_smul (3 / 2 : ℝ)
    have hsum : Continuous fun n : Torus d L → Sphere => ∑ x, recorded n x :=
      continuous_finsetSum _ fun x _ => hrec x
    exact ((hsum.const_smul ((Fintype.card (Torus d L) : ℝ)⁻¹)).norm).pow 2
  have hint : Integrable g μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun n => hC n (Set.mem_univ n))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun n => sq_nonneg _) hint (0.06 ^ 2)
  have hevent : 1 - e ≤ μ.real {n | (0.06 : ℝ) ^ 2 ≤ g n} := by
    have hmeas : MeasurableSet {n | (0.06 : ℝ) ^ 2 ≤ g n} :=
      measurableSet_le measurable_const hcont.measurable
    have hsub : {n | (0.06 : ℝ) ^ 2 ≤ g n}ᶜ ⊆ (AlignedEvent w)ᶜ := by
      refine Set.compl_subset_compl.mpr fun n hn => ?_
      exact pow_le_pow_left₀ (by norm_num) (macro_mean_of_aligned w hw1 hn) 2
    have hle : μ.real {n | (0.06 : ℝ) ^ 2 ≤ g n}ᶜ ≤ e :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono hsub).trans hprob)
    rw [probReal_compl_eq_one_sub hmeas] at hle
    linarith
  have hlow : (0.06 : ℝ) ^ 2 * (1 - e) ≤ ∫ n, g n ∂μ :=
    (mul_le_mul_of_nonneg_left hevent (by positivity)).trans hmarkov
  rw [hg, hmoment] at hlow
  have hreal := sec_1_1_order_real_proof τ hτ.1 U T
  have hsplit : ((Fintype.card (Torus d L) : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y ∈ Finset.univ.erase x,
      stagger x * stagger y *
        (expect T⁻¹ (hubbard (onBonds τ) U) (∑ a : Fin 3, spinOp x a * spinOp y a)).re
      ≤ (orderQ stagger (onBonds τ) U T).re := by
    have hq : (orderQ stagger (onBonds τ) U T).re
        = ((Fintype.card (Torus d L) : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, stagger x * stagger y *
          (expect T⁻¹ (hubbard (onBonds τ) U) (∑ a : Fin 3, spinOp x a * spinOp y a)).re := by
      have hc : ((Fintype.card (Torus d L) : ℂ) ^ 2)⁻¹
          = (((Fintype.card (Torus d L) : ℝ) ^ 2)⁻¹ : ℝ) := by
        push_cast
        rfl
      rw [orderQ, hc, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun y _ => Complex.re_ofReal_mul _ _
    rw [hq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), le_add_iff_nonneg_left]
    refine mul_nonneg (mul_self_nonneg _) ?_
    rw [expect_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => macro_expect_nonneg T⁻¹ hH (spinOp_isHermitian x a)
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · rw [Complex.ofReal_re, lowerBound, ← he]
    have hcard : (Fintype.card (Torus d L) : ℝ) = (L : ℝ) ^ d := by
      rw [torus_card]
      push_cast
      rfl
    rw [hcard] at hlow hsplit
    linarith
  · rw [Complex.ofReal_im, hreal]

end ThermalHubbard
