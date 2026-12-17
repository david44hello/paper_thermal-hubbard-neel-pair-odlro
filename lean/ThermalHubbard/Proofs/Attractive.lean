-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import ThermalHubbard.Proofs.ParticleHole
public import ThermalHubbard.Proofs.SpinSymmetry

/-!
# The attractive model on a bipartite lattice

The partial particle-hole transformation, and the pair and charge correlations of the attractive
model in terms of the spin correlations of the repulsive model.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The signs `ε` are `±1`, the strengths `τ` are symmetric, and they vanish unless the two sites
have opposite signs. -/
structure AttrBipartite (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) : Prop where
  sign : ∀ x, ε x = 1 ∨ ε x = -1
  symm : ∀ x y, τ x y = τ y x
  bipartite : ∀ x y, τ x y ≠ 0 → ε x * ε y = -1

omit [Fintype Λ] [DecidableEq Λ] in
theorem attr_sign_sq {ε : Λ → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x : Λ) :
    (ε x : ℂ) * (ε x : ℂ) = 1 := by
  rcases hε x with h | h <;> simp [h]

omit [DecidableEq Λ] in
theorem attr_conj_sum {ι : Type*} (W : FockOp Λ) (s : Finset ι) (f : ι → FockOp Λ) :
    W * (∑ i ∈ s, f i) * Wᴴ = ∑ i ∈ s, W * f i * Wᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq Λ] in
theorem attr_conj_smul (W : FockOp Λ) (c : ℂ) (A : FockOp Λ) :
    W * (c • A) * Wᴴ = c • (W * A * Wᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem attr_conj_cre {W : FockOp Λ} {k : Mode Λ} {e : ℝ}
    (h : W * ann k * Wᴴ = (e : ℂ) • cre k) : W * cre k * Wᴴ = (e : ℂ) • ann k := by
  rw [ph_conj_cre, h, conjTranspose_smul, ph_cre_conjTranspose]
  simp

/-- A hop between modes that are both turned into holes is reversed. -/
theorem attr_hop_flip {W : FockOp Λ} (hW' : Wᴴ * W = 1) {k l : Mode Λ} {e e' : ℝ} (hkl : k ≠ l)
    (hk : W * ann k * Wᴴ = (e : ℂ) • cre k) (hl : W * ann l * Wᴴ = (e' : ℂ) • cre l)
    (hee : e * e' = -1) : W * (cre k * ann l) * Wᴴ = cre l * ann k := by
  rw [ph_conj_mul hW', attr_conj_cre hk, hl, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, hee, ph_ann_cre_ne hkl]
  simp

omit [Fintype Λ] [DecidableEq Λ] in
theorem attr_ne_of_hop {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) {x y : Λ}
    (hxy : τ x y ≠ 0) : x ≠ y := by
  rintro rfl
  have h1 := h.bipartite x x hxy
  rcases h.sign x with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

/-- The hopping term of one spin species. -/
noncomputable def attrHop (τ : Λ → Λ → ℝ) (σ : Fin 2) : FockOp Λ :=
  ∑ x : Λ, ∑ y : Λ, (τ x y : ℂ) • (cre (x, σ) * ann (y, σ))

theorem attr_hopping_split (τ : Λ → Λ → ℝ) :
    hoppingTerm τ = -(attrHop τ 0 + attrHop τ 1) := by
  simp only [hoppingTerm, attrHop, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem attr_hop_conj_flip {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) {W : FockOp Λ}
    (hW' : Wᴴ * W = 1) (σ : Fin 2)
    (hσ : ∀ x, W * ann (x, σ) * Wᴴ = (ε x : ℂ) • cre (x, σ)) :
    W * attrHop τ σ * Wᴴ = attrHop τ σ := by
  rw [attrHop, attr_conj_sum]
  simp only [attr_conj_sum, attr_conj_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hxy : τ x y = 0
  · rw [h.symm y x, hxy]
    simp
  · rw [attr_hop_flip hW' (fun hc => attr_ne_of_hop h hxy (congrArg Prod.fst hc)) (hσ x) (hσ y)
      (h.bipartite x y hxy), h.symm x y]

theorem attr_hop_conj_fix (τ : Λ → Λ → ℝ) {W : FockOp Λ} (hW' : Wᴴ * W = 1) (σ : Fin 2)
    (hσ : ∀ x, W * ann (x, σ) * Wᴴ = ann (x, σ)) :
    W * attrHop τ σ * Wᴴ = attrHop τ σ := by
  rw [attrHop, attr_conj_sum]
  simp only [attr_conj_sum, attr_conj_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [ph_conj_mul hW', ph_conj_cre, hσ, hσ, ← cre]

theorem attr_num_flip {W : FockOp Λ} (hW' : Wᴴ * W = 1) {k : Mode Λ} {e : ℝ}
    (he : (e : ℂ) * (e : ℂ) = 1) (hk : W * ann k * Wᴴ = (e : ℂ) • cre k) :
    W * modeNum k * Wᴴ = 1 - modeNum k := by
  rw [modeNum, ph_conj_mul hW', attr_conj_cre hk, hk, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he,
    one_smul, ph_ann_cre]

theorem attr_num_fix {W : FockOp Λ} (hW' : Wᴴ * W = 1) {k : Mode Λ}
    (hk : W * ann k * Wᴴ = ann k) : W * modeNum k * Wᴴ = modeNum k := by
  rw [modeNum, ph_conj_mul hW', ph_conj_cre, hk, ← cre]

theorem attr_conj_one {W : FockOp Λ} (hW : W * Wᴴ = 1) : W * 1 * Wᴴ = 1 := by
  rw [Matrix.mul_one, hW]

omit [DecidableEq Λ] in
theorem attr_conj_sub (W A B : FockOp Λ) : W * (A - B) * Wᴴ = W * A * Wᴴ - W * B * Wᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq Λ] in
theorem attr_conj_add (W A B : FockOp Λ) : W * (A + B) * Wᴴ = W * A * Wᴴ + W * B * Wᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul]

/-- The partial particle-hole transformation on any set of sites with signs `ε`. -/
theorem attr_shiba {ε : Λ → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) :
    ∃ W : FockOp Λ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ (∀ x, W * ann (x, 0) * Wᴴ = ann (x, 0)) ∧
      (∀ x, W * ann (x, 1) * Wᴴ = (ε x : ℂ) • cre (x, 1)) := by
  obtain ⟨W, hW, hW', h⟩ := ph_exists (Finset.univ.filter fun k : Mode Λ => k.2 = 1)
    (fun k => if k.2 = 1 then ε k.1 else 1) (fun k => by
      by_cases hk : k.2 = 1
      · simpa [hk] using hε k.1
      · simp [hk])
  refine ⟨W, hW, hW', fun x => ?_, fun x => ?_⟩
  · simpa using h (x, 0)
  · simpa using h (x, 1)

theorem attr_hubbard_conj {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) {W : FockOp Λ}
    (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) (h0 : ∀ x, W * ann (x, 0) * Wᴴ = ann (x, 0))
    (h1 : ∀ x, W * ann (x, 1) * Wᴴ = (ε x : ℂ) • cre (x, 1)) (U : ℝ) :
    W * hubbard τ U * Wᴴ =
      hubbard τ (-U) + ((U / 2 * (Fintype.card Λ : ℝ) : ℝ) : ℂ) • 1 := by
  have hhop : W * hoppingTerm τ * Wᴴ = hoppingTerm τ := by
    rw [attr_hopping_split, Matrix.mul_neg, Matrix.neg_mul, attr_conj_add,
      attr_hop_conj_fix τ hW' 0 h0, attr_hop_conj_flip h hW' 1 h1]
  have hdef : ∀ x, W * defect x * Wᴴ = 1 - defect x := by
    intro x
    have hn : W * (siteNum x - 1) * Wᴴ = modeNum (x, 0) - modeNum (x, 1) := by
      rw [attr_conj_sub, siteNum, attr_conj_add, attr_num_fix hW' (h0 x),
        attr_num_flip hW' (attr_sign_sq h.sign x) (h1 x), attr_conj_one hW]
      abel
    have s0 : modeNum (x, 0) * modeNum (x, 0) = modeNum (x, 0) := ph_num_sq (x, 0)
    have s1 : modeNum (x, 1) * modeNum (x, 1) = modeNum (x, 1) := ph_num_sq (x, 1)
    rw [defect, pow_two, ph_conj_mul hW', hn, siteNum]
    have expand : ∀ A B : FockOp Λ, A * A = A → B * B = B →
        (A - B) * (A - B) = 1 - (A + B - 1) * (A + B - 1) := by
      intro A B hA hB
      have : (A - B) * (A - B) + (A + B - 1) * (A + B - 1)
          = (2 : ℂ) • (A * A) + (2 : ℂ) • (B * B) - (2 : ℂ) • A - (2 : ℂ) • B + 1 := by
        simp only [two_smul]
        noncomm_ring
      rw [hA, hB] at this
      rw [eq_sub_iff_add_eq, this]
      abel
    exact expand _ _ s0 s1
  have hD : W * defectSum * Wᴴ = -defectSum + ((1 / 2 * (Fintype.card Λ : ℝ) : ℝ) : ℂ) • 1 := by
    rw [defectSum, attr_conj_smul, attr_conj_sum]
    simp only [hdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    abel
  rw [hubbard, attr_conj_add, attr_conj_smul, hhop, hD, hubbard, smul_add, smul_smul, smul_neg]
  push_cast
  rw [neg_smul, add_assoc]
  congr 3
  ring

/-- Half filling on a bipartite lattice. -/
theorem attr_half_filling {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) (u β : ℝ) (x : Λ) :
    expect β (hubbard τ u) (siteNum x) = 1 := by
  obtain ⟨W, hW, hW', hc⟩ := ph_exists (Finset.univ : Finset (Mode Λ)) (fun k => ε k.1)
    (fun k => h.sign k.1)
  have hc' : ∀ k, W * ann k * Wᴴ = (ε k.1 : ℂ) • cre k := fun k => by simpa using hc k
  have hnum : ∀ y, W * siteNum y * Wᴴ = (2 : ℂ) • 1 - siteNum y := by
    intro y
    rw [siteNum, attr_conj_add, attr_num_flip hW' (attr_sign_sq h.sign y) (hc' (y, 0)),
      attr_num_flip hW' (attr_sign_sq h.sign y) (hc' (y, 1)), two_smul]
    abel
  have hdef : ∀ y, W * defect y * Wᴴ = defect y := by
    intro y
    have hn : W * (siteNum y - 1) * Wᴴ = -(siteNum y - 1) := by
      rw [attr_conj_sub, hnum, attr_conj_one hW, two_smul]
      abel
    rw [defect, pow_two, ph_conj_mul hW', hn, neg_mul_neg]
  have hH : W * hubbard τ u * Wᴴ = hubbard τ u + (0 : ℂ) • 1 := by
    rw [hubbard, attr_conj_add, attr_conj_smul, attr_hopping_split, Matrix.mul_neg, Matrix.neg_mul,
      attr_conj_add, attr_hop_conj_flip h hW' 0 (fun y => hc' (y, 0)),
      attr_hop_conj_flip h hW' 1 (fun y => hc' (y, 1)), defectSum, attr_conj_smul, attr_conj_sum]
    simp only [hdef, zero_smul, add_zero]
  have hE := expect_conj β hW hW' hH (siteNum x)
  rw [hnum, expect_sub, expect_smul, expect_one β (hubbard_isHermitian τ h.symm u)] at hE
  linear_combination (-1 / 2 : ℂ) * hE

theorem attr_spin_raise (x : Λ) :
    cre (x, 0) * ann (x, 1) = spinOp x 0 + Complex.I • spinOp x 1 := by
  simp only [spinOp, pauli, Fin.sum_univ_two, smul_add, smul_smul]
  simp [← mul_assoc]
  match_scalars <;>
    first
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

theorem attr_spin_lower (x : Λ) :
    cre (x, 1) * ann (x, 0) = spinOp x 0 - Complex.I • spinOp x 1 := by
  simp only [spinOp, pauli, Fin.sum_univ_two, smul_add, smul_smul]
  simp [← mul_assoc]
  match_scalars <;>
    first
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

theorem attr_spin_third (x : Λ) :
    spinOp x 2 = (1 / 2 : ℂ) • (modeNum (x, 0) - modeNum (x, 1)) := by
  simp [spinOp, pauli, Fin.sum_univ_two, modeNum, sub_eq_add_neg]

theorem attr_stag_comm {ε : Λ → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) :
    symStag ε 0 * symStag ε 1 - symStag ε 1 * symStag ε 0 = Complex.I • symTotal Λ 2 := by
  rw [symStag, symStag, Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y x => ((ε y : ℂ) • spinOp y 1) * ((ε x : ℂ) • spinOp x 0))]
  rw [← Finset.sum_sub_distrib, symTotal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← smul_sub, (sym_spin_commutator x x).1, ite_eq_left rfl, attr_sign_sq hε, one_smul]
  · intro y _ hy
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (ε y : ℂ), ← smul_sub, (sym_spin_commutator x y).1, ite_eq_right (Ne.symm hy), smul_zero]
  · simp

/-- The product of the weighted raising and lowering operators. -/
theorem attr_raise_lower {ε : Λ → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) :
    (∑ x, (ε x : ℂ) • (cre (x, 0) * ann (x, 1))) * (∑ x, (ε x : ℂ) • (cre (x, 1) * ann (x, 0)))
      = symStag ε 0 * symStag ε 0 + symStag ε 1 * symStag ε 1 + symTotal Λ 2 := by
  have hp : ∑ x, (ε x : ℂ) • (cre (x, 0) * ann (x, 1)) = symStag ε 0 + Complex.I • symStag ε 1 := by
    simp only [attr_spin_raise, smul_add, Finset.sum_add_distrib, symStag, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  have hm : ∑ x, (ε x : ℂ) • (cre (x, 1) * ann (x, 0)) = symStag ε 0 - Complex.I • symStag ε 1 := by
    simp only [attr_spin_lower, smul_sub, Finset.sum_sub_distrib, symStag, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  have hc := attr_stag_comm hε
  rw [hp, hm, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hT : symTotal Λ 2 = -(Complex.I • (symStag ε 0 * symStag ε 1 - symStag ε 1 * symStag ε 0)) := by
    rw [hc, smul_smul, Complex.I_mul_I]
    simp
  rw [hT, smul_sub]
  module

/-- The pair order of the attractive model is two thirds of the spin order. -/
theorem attr_pair {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) (U T : ℝ) :
    orderP τ U T = 2 * orderQ ε τ U T / 3 := by
  obtain ⟨W, hW, hW', h0, h1⟩ := attr_shiba h.sign
  have hH := attr_hubbard_conj h hW hW' h0 h1 U
  have hraise : W * (∑ x, (ε x : ℂ) • (cre (x, 0) * ann (x, 1))) * Wᴴ = ∑ x, (pairOp x)ᴴ := by
    rw [attr_conj_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [attr_conj_smul, ph_conj_mul hW', ph_conj_cre, h0, h1, Matrix.mul_smul, smul_smul,
      attr_sign_sq h.sign, one_smul, pairOp, conjTranspose_mul, ← cre, ← cre]
  have hlower : W * (∑ x, (ε x : ℂ) • (cre (x, 1) * ann (x, 0))) * Wᴴ = ∑ x, pairOp x := by
    rw [attr_conj_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [attr_conj_smul, ph_conj_mul hW', attr_conj_cre (h1 x), h0, Matrix.smul_mul, smul_smul,
      attr_sign_sq h.sign, one_smul, pairOp]
  have hsum : ∑ x, ∑ y, pairCorr τ (-U) T x y
      = expect T⁻¹ (hubbard τ (-U)) ((∑ x, (pairOp x)ᴴ) * ∑ x, pairOp x) := by
    rw [Finset.sum_mul_sum, expect_sum]
    exact Finset.sum_congr rfl fun x _ => (expect_sum _ _ _ _).symm
  rw [orderP, hsum, ← hraise, ← hlower, ← ph_conj_mul hW', expect_conj T⁻¹ hW hW' hH,
    attr_raise_lower h.sign, expect_add, expect_add, sym_total_mean, (sym_second_moments ε τ U T⁻¹).1,
    (sym_second_moments ε τ U T⁻¹).2, sym_orderQ_three]
  ring

/-- The staggered charge order of the attractive model is four thirds of the spin order. -/
theorem attr_charge {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) (U T : ℝ) :
    orderC ε τ U T = 4 * orderQ ε τ U T / 3 := by
  obtain ⟨W, hW, hW', h0, h1⟩ := attr_shiba h.sign
  have hH := attr_hubbard_conj h hW hW' h0 h1 U
  have hthird : W * ((2 : ℂ) • symStag ε 2) * Wᴴ = ∑ x, (ε x : ℂ) • (siteNum x - 1) := by
    rw [attr_conj_smul, symStag, attr_conj_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [attr_conj_smul, attr_spin_third, attr_conj_smul, attr_conj_sub, attr_num_fix hW' (h0 x),
      attr_num_flip hW' (attr_sign_sq h.sign x) (h1 x), siteNum]
    module
  have hsum : ∑ x, ∑ y, ((ε x * ε y : ℝ) : ℂ) * chargeCorr τ (-U) T x y
      = expect T⁻¹ (hubbard τ (-U))
        ((∑ x, (ε x : ℂ) • (siteNum x - 1)) * ∑ x, (ε x : ℂ) • (siteNum x - 1)) := by
    rw [Finset.sum_mul_sum, expect_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [expect_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, expect_smul, chargeCorr]
    push_cast
    rfl
  rw [orderC, hsum, ← hthird, ← ph_conj_mul hW', expect_conj T⁻¹ hW hW' hH, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, expect_smul, sym_orderQ_three]
  ring

/-- The expectation of `A† A` in a Gibbs state, and the order parameter `q_N`, are real. -/
theorem attr_orderQ_real (ε : Λ → ℝ) {τ : Λ → Λ → ℝ} (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) :
    (orderQ ε τ U T).im = 0 := by
  have hherm : ∀ a, (symStag ε a)ᴴ = symStag ε a := by
    intro a
    rw [symStag, conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_smul, (spinOp_isHermitian x a).eq]
    simp
  rw [← Complex.conj_eq_iff_im, sym_orderQ, map_mul, map_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h := expect_conjTranspose T⁻¹ (hubbard_isHermitian τ hτ U) (symStag ε a * symStag ε a)
    rw [conjTranspose_mul, hherm] at h
    exact h.symm

theorem attr_pairCorr_isHermitian {τ : Λ → Λ → ℝ} (hτ : ∀ x y, τ x y = τ y x) (u T : ℝ) :
    (pairCorr τ u T).IsHermitian := by
  ext x y
  rw [conjTranspose_apply, pairCorr, pairCorr, ← expect_conjTranspose T⁻¹ (hubbard_isHermitian τ hτ u),
    conjTranspose_mul, conjTranspose_conjTranspose]

/-- A Hermitian matrix has an eigenvalue that is at least the mean of its quadratic form on the
constant vector. -/
theorem attr_exists_eigenvalue {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    ∃ i, (∑ x, ∑ y, M x y).re ≤ Fintype.card m * hM.eigenvalues i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  refine ⟨i, ?_⟩
  set c := hM.eigenvalues i with hc
  have hpsd : ((c : ℂ) • (1 : Matrix m m ℂ) - M).PosSemidef := by
    have hdiag : (diagonal fun j => ((c - hM.eigenvalues j : ℝ) : ℂ)).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro j
      exact_mod_cast sub_nonneg.mpr (hi j (Finset.mem_univ j))
    have h := hdiag.mul_mul_conjTranspose_same (hM.eigenvectorUnitary : Matrix m m ℂ)
    convert h using 1
    have hU : (hM.eigenvectorUnitary : Matrix m m ℂ) * (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    have hs : M = (hM.eigenvectorUnitary : Matrix m m ℂ)
        * diagonal (fun j => (hM.eigenvalues j : ℂ)) * (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ :=
      hM.spectral_theorem
    have hd : (diagonal fun j => ((c - hM.eigenvalues j : ℝ) : ℂ))
        = (c : ℂ) • (1 : Matrix m m ℂ) - diagonal fun j => (hM.eigenvalues j : ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, ← hs]
  have h := hpsd.dotProduct_mulVec_nonneg (fun _ => 1)
  have hval : star (fun _ : m => (1 : ℂ)) ⬝ᵥ (((c : ℂ) • (1 : Matrix m m ℂ) - M) *ᵥ fun _ => 1)
      = (Fintype.card m : ℂ) * c - ∑ x, ∑ y, M x y := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [dotProduct, mulVec, mul_comm]
  rw [hval] at h
  have h' := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at h'
  linarith

theorem attr_eigenvalue [Nonempty Λ] {ε : Λ → ℝ} {τ : Λ → Λ → ℝ} (h : AttrBipartite ε τ) (U T : ℝ) :
    ∃ hM : (pairCorr τ (-U) T).IsHermitian, ∃ i,
      2 * (Fintype.card Λ : ℝ) * (orderQ ε τ U T).re / 3 ≤ hM.eigenvalues i := by
  refine ⟨attr_pairCorr_isHermitian h.symm _ _, ?_⟩
  obtain ⟨i, hi⟩ := attr_exists_eigenvalue (attr_pairCorr_isHermitian h.symm (-U) T)
  refine ⟨i, ?_⟩
  have hN : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hp := attr_pair h U T
  have hsum : ∑ x, ∑ y, pairCorr τ (-U) T x y
      = ((Fintype.card Λ : ℝ) ^ 2 * (2 / 3) : ℝ) * orderQ ε τ U T := by
    have hN' : (Fintype.card Λ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [orderP] at hp
    have := congrArg (fun z => (Fintype.card Λ : ℂ) ^ 2 * z) hp
    simp only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN'), one_mul] at this
    rw [this]
    push_cast
    ring
  rw [hsum, Complex.re_ofReal_mul] at hi
  have : (Fintype.card Λ : ℝ) * (2 * (Fintype.card Λ : ℝ) * (orderQ ε τ U T).re / 3)
      ≤ Fintype.card Λ * (attr_pairCorr_isHermitian h.symm (-U) T).eigenvalues i := by
    calc _ = (Fintype.card Λ : ℝ) ^ 2 * (2 / 3) * (orderQ ε τ U T).re := by ring
      _ ≤ _ := hi
  exact le_of_mul_le_mul_left this hN

end ThermalHubbard
