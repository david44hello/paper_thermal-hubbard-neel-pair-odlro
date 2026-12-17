-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import ThermalHubbard.Defs.Spin
public import ThermalHubbard.Proofs.Car
public import ThermalHubbard.Proofs.Embed

/-!
# The second-order effective Hamiltonian on the singly occupied subspace

Two hops that start and end in the singly occupied subspace give the Heisenberg exchange.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Reordering of two hops, when the last annihilated mode `n` is not the created mode `m`. -/
theorem eff_reorder (k l m n : Mode Λ) (hnm : n ≠ m) :
    (cre k * ann l) * (cre m * ann n) =
      (if l = m then cre k * ann n else 0) - (cre k * ann n) * (cre m * ann l) := by
  have h1 : ann l * cre m = (if l = m then 1 else 0) - cre m * ann l :=
    eq_sub_of_add_eq (sec_1_1_car_mixed_proof l m)
  have h2 : ann l * ann n = -(ann n * ann l) :=
    eq_neg_of_add_eq_zero_left (sec_1_1_car_ann_proof l n)
  have h3 : cre m * ann n = -(ann n * cre m) := by
    have h := sec_1_1_car_mixed_proof n m
    rw [ite_eq_right hnm] at h
    exact eq_neg_of_add_eq_zero_right h
  calc (cre k * ann l) * (cre m * ann n)
      = cre k * (ann l * cre m) * ann n := by simp only [Matrix.mul_assoc]
    _ = cre k * (if l = m then 1 else 0) * ann n - cre k * cre m * (ann l * ann n) := by
        rw [h1]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = cre k * (if l = m then 1 else 0) * ann n + cre k * (cre m * ann n) * ann l := by
        rw [h2]; simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
    _ = cre k * (if l = m then 1 else 0) * ann n - (cre k * ann n) * (cre m * ann l) := by
        rw [h3]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
    _ = _ := by split_ifs <;> simp

omit [DecidableEq Λ] in
/-- The Fierz identity for the Pauli matrices, with operator coefficients. -/
theorem eff_fierz (A B : Fin 2 → Fin 2 → FockOp Λ) :
    ∑ σ : Fin 2, ∑ σ' : Fin 2, A σ σ' * B σ' σ =
      (2 : ℂ) • ∑ a : Fin 3,
        ((1 / 2 : ℂ) • ∑ σ : Fin 2, ∑ σ' : Fin 2, pauli a σ σ' • A σ σ') *
          ((1 / 2 : ℂ) • ∑ σ : Fin 2, ∑ σ' : Fin 2, pauli a σ σ' • B σ σ')
      + (1 / 2 : ℂ) • ((A 0 0 + A 1 1) * (B 0 0 + B 1 1)) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, pauli, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, smul_add, smul_smul]
  match_scalars <;> first | ring1 | (ring_nf; rw [Complex.I_sq]; ring1)

theorem eff_exchange_sum (x y : Λ) (hxy : x ≠ y) :
    ∑ σ : Fin 2, ∑ σ' : Fin 2, (cre (x, σ) * ann (y, σ)) * (cre (y, σ') * ann (x, σ')) =
      siteNum x - ((2 : ℂ) • ∑ a : Fin 3, spinOp x a * spinOp y a
        + (1 / 2 : ℂ) • (siteNum x * siteNum y)) := by
  have hF := eff_fierz (Λ := Λ) (fun σ σ' => cre (x, σ) * ann (x, σ'))
    (fun σ σ' => cre (y, σ) * ann (y, σ'))
  have hR : ∀ σ σ' : Fin 2, (cre (x, σ) * ann (y, σ)) * (cre (y, σ') * ann (x, σ')) =
      (if σ = σ' then cre (x, σ) * ann (x, σ') else 0)
        - (cre (x, σ) * ann (x, σ')) * (cre (y, σ') * ann (y, σ)) := by
    intro σ σ'
    rw [eff_reorder _ _ _ _ (by simp [hxy])]
    simp
  simp only [hR, Finset.sum_sub_distrib]
  rw [hF]
  simp [siteNum, modeNum, spinOp, Fin.sum_univ_two]

theorem eff_spin_spin_embed (x y : Λ) (a : Fin 3) :
    (embed Λ)ᴴ * (spinOp x a * spinOp y a) * embed Λ = siteSpin x a * siteSpin y a := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, spinOp_mul_embed, ← Matrix.mul_assoc (spinOp x a),
    spinOp_mul_embed, Matrix.mul_assoc, ← Matrix.mul_assoc, embed_isometry, Matrix.one_mul]

theorem embed_exchange (x y : Λ) (hxy : x ≠ y) :
    (embed Λ)ᴴ * (∑ σ : Fin 2, ∑ σ' : Fin 2,
        (cre (x, σ) * ann (y, σ)) * (cre (y, σ') * ann (x, σ'))) * embed Λ
      = (1 / 2 : ℂ) • 1 - (2 : ℂ) • ∑ a : Fin 3, siteSpin x a * siteSpin y a := by
  have h1 : (embed Λ)ᴴ * siteNum x * embed Λ = 1 := by
    rw [Matrix.mul_assoc, siteNum_mul_embed, embed_isometry]
  have h2 : (embed Λ)ᴴ * (siteNum x * siteNum y) * embed Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, siteNum_mul_embed, siteNum_mul_embed, embed_isometry]
  rw [eff_exchange_sum x y hxy]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, h1, h2, eff_spin_spin_embed]
  module

theorem embed_hopping_embed (w : Λ → Λ → ℝ) (hw0 : ∀ x, w x x = 0) :
    (embed Λ)ᴴ * hoppingTerm w * embed Λ = 0 := by
  simp only [hoppingTerm, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun σ _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [hw0]
  · rw [embed_hop_embed x y hxy σ, smul_zero]

theorem defectSum_mul_hopping_embed (w : Λ → Λ → ℝ) (hw0 : ∀ x, w x x = 0) :
    defectSum * (hoppingTerm w * embed Λ) = hoppingTerm w * embed Λ := by
  simp only [hoppingTerm, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [hw0]
  · rw [defectSum_mul_hop_embed x y hxy σ]

/-- The second-order term of one bond `(x, y)`: only the hop that undoes the first one survives. -/
theorem eff_bond (w : Λ → Λ → ℝ) (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x, w x x = 0) (x y : Λ) :
    ∑ σ : Fin 2, ∑ x' : Λ, ∑ y' : Λ, ∑ σ' : Fin 2, ((w x y : ℂ) * (w x' y' : ℂ)) •
        ((embed Λ)ᴴ * ((cre (x, σ) * ann (y, σ)) * (cre (x', σ') * ann (y', σ'))) * embed Λ)
      = ((w x y : ℂ) ^ 2) •
        ((1 / 2 : ℂ) • 1 - (2 : ℂ) • ∑ a : Fin 3, siteSpin x a * siteSpin y a) := by
  by_cases hxy : x = y
  · subst hxy; simp [hw0]
  rw [← embed_exchange x y hxy]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [hw y x, sq]
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun σ' _ => ?_
    by_cases h : y = y'
    · subst h; simp [hw0]
    · rw [embed_hop_hop_embed x y y y' hxy h σ σ' (fun hc => hy' hc.2), smul_zero]
  · simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun σ' _ => ?_
    by_cases h : x' = y'
    · subst h; simp [hw0]
    · rw [embed_hop_hop_embed x y x' y' hxy h σ σ' (fun hc => hx' hc.1), smul_zero]
  · simp

theorem eff_expand (w : Λ → Λ → ℝ) :
    (embed Λ)ᴴ * hoppingTerm w * hoppingTerm w * embed Λ =
      ∑ x : Λ, ∑ y : Λ, ∑ σ : Fin 2, ∑ x' : Λ, ∑ y' : Λ, ∑ σ' : Fin 2,
        ((w x y : ℂ) * (w x' y' : ℂ)) •
          ((embed Λ)ᴴ * ((cre (x, σ) * ann (y, σ)) * (cre (x', σ') * ann (y', σ'))) * embed Λ) := by
  rw [Matrix.mul_assoc (embed Λ)ᴴ]
  simp only [hoppingTerm, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  -- The first pass puts the sum of the left factor outside.
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
    smul_smul]

theorem effective_hamiltonian (w : Λ → Λ → ℝ) (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x, w x x = 0) :
    -((embed Λ)ᴴ * hoppingTerm w * hoppingTerm w * embed Λ)
      = heisenberg (fun x y => 4 * w x y ^ 2) - ((1 / 2 * ∑ x, ∑ y, w x y ^ 2 : ℝ) : ℂ) • 1 := by
  rw [eff_expand]
  simp only [eff_bond w hw hw0, heisenberg]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum (r := (1 / 2 : ℂ)),
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  module

theorem embed_order_embed (ε : Λ → ℝ) :
    (embed Λ)ᴴ * (((Fintype.card Λ : ℂ) ^ 2)⁻¹ • ∑ x, ∑ y, ((ε x * ε y : ℝ) : ℂ) • ∑ a : Fin 3, spinOp x a * spinOp y a) * embed Λ
      = ((Fintype.card Λ : ℂ) ^ 2)⁻¹ • ∑ a : Fin 3, (∑ x, (ε x : ℂ) • siteSpin x a) ^ 2 := by
  have hsq : ∀ a : Fin 3, (∑ x : Λ, (ε x : ℂ) • siteSpin x a) ^ 2 =
      ∑ x : Λ, ∑ y : Λ, ((ε x * ε y : ℝ) : ℂ) • (siteSpin x a * siteSpin y a) := by
    intro a
    rw [sq, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  simp only [hsq]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    eff_spin_spin_embed, Finset.smul_sum]
  exact ((Finset.sum_comm).trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)).symm

end ThermalHubbard
