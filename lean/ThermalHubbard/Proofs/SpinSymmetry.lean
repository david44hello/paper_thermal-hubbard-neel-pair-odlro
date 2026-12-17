-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.Bilinear
public import ThermalHubbard.Proofs.GibbsBasic

/-!
# Spin-rotation invariance of the Hubbard model

The commutation relations of the spin operators, the conservation of the total spin, and their
consequences for Gibbs expectations.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The one-particle matrix of `S_x^a`. -/
noncomputable def symSpinMat (x : Λ) (a : Fin 3) : Matrix (Mode Λ) (Mode Λ) ℂ :=
  Matrix.of fun k l => if k.1 = x ∧ l.1 = x then (1 / 2 : ℂ) * pauli a k.2 l.2 else 0

theorem sym_mat_mul_ne {x y : Λ} (hxy : x ≠ y) (a b : Fin 3) :
    symSpinMat x a * symSpinMat y b = 0 := by
  ext ⟨k, σ⟩ ⟨l, ρ⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases h : m.1 = x
  · have : m.1 ≠ y := fun h' => hxy (h.symm.trans h')
    simp [symSpinMat, this]
  · simp [symSpinMat, h]

theorem sym_mat_mul_self (x : Λ) (a b : Fin 3) :
    symSpinMat x a * symSpinMat x b = Matrix.of fun k l : Mode Λ =>
      if k.1 = x ∧ l.1 = x then (1 / 4 : ℂ) * (pauli a * pauli b) k.2 l.2 else 0 := by
  ext ⟨k, σ⟩ ⟨l, ρ⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · by_cases hk : k = x <;> by_cases hl : l = x
    · simp only [symSpinMat, of_apply, hk, hl, and_self, ite_true, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    all_goals simp [symSpinMat, hk, hl]
  · intro m _ hm
    simp [symSpinMat, hm]
  · simp

/-- The commutation relations of the three spin components, in cyclic order. -/
theorem sym_spin_commutator (x y : Λ) :
    (spinOp x 0 * spinOp y 1 - spinOp y 1 * spinOp x 0 =
      if x = y then Complex.I • spinOp x 2 else 0) ∧
    (spinOp x 1 * spinOp y 2 - spinOp y 2 * spinOp x 1 =
      if x = y then Complex.I • spinOp x 0 else 0) ∧
    (spinOp x 2 * spinOp y 0 - spinOp y 0 * spinOp x 2 =
      if x = y then Complex.I • spinOp x 1 else 0) := by
  have key : ∀ a b c : Fin 3, (pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) →
      spinOp x a * spinOp y b - spinOp y b * spinOp x a =
        if x = y then Complex.I • spinOp x c else 0 := by
    intro a b c habc
    rw [spinOp_eq_bil x a, spinOp_eq_bil y b, bil_commutator]
    change bil (symSpinMat x a * symSpinMat y b - symSpinMat y b * symSpinMat x a) = _
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, spinOp_eq_bil x c, ← bil_smul]
      congr 1
      rw [sym_mat_mul_self, sym_mat_mul_self]
      ext ⟨k, σ⟩ ⟨l, ρ⟩
      have h := congrFun (congrFun habc σ) ρ
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      by_cases hkl : k = x ∧ l = x
      · simp only [Matrix.sub_apply, of_apply, hkl, and_self, ite_true, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 / 4 : ℂ) * h
      · simp [hkl]
    · rw [ite_eq_right hxy, sym_mat_mul_ne hxy, sym_mat_mul_ne (Ne.symm hxy), sub_zero]
      have : bil (0 : Matrix (Mode Λ) (Mode Λ) ℂ) = 0 := by simp [bil]
      exact this
  refine ⟨key 0 1 2 ?_, key 1 2 0 ?_, key 2 0 1 ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli] <;>
      ring_nf <;> simp [Complex.I_sq]

/-- The total spin `∑ₓ S_x^a`. -/
noncomputable def symTotal (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (a : Fin 3) : FockOp Λ :=
  ∑ x : Λ, spinOp x a

/-- The weighted spin `∑ₓ ε_x S_x^a`. -/
noncomputable def symStag (ε : Λ → ℝ) (a : Fin 3) : FockOp Λ := ∑ x : Λ, (ε x : ℂ) • spinOp x a

theorem sym_total_eq_bil (a : Fin 3) :
    symTotal Λ a = bil (Matrix.of fun k l : Mode Λ =>
      if k.1 = l.1 then (1 / 2 : ℂ) * pauli a k.2 l.2 else 0) := by
  simp only [symTotal, spinOp_eq_bil]
  rw [← bil_sum]
  congr 1
  ext ⟨k, σ⟩ ⟨l, ρ⟩
  rw [Matrix.sum_apply]
  simp only [of_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k] <;> simp +contextual [eq_comm]
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun x _ => ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hkl rfl

theorem sym_commute_of_bil {a b : Matrix (Mode Λ) (Mode Λ) ℂ} (h : a * b = b * a) :
    Commute (bil a) (bil b) := by
  have := bil_commutator a b
  rw [h, sub_self] at this
  have h0 : bil (0 : Matrix (Mode Λ) (Mode Λ) ℂ) = 0 := by simp [bil]
  rw [h0] at this
  exact sub_eq_zero.mp this

theorem sym_hopping_commute (τ : Λ → Λ → ℝ) (a : Fin 3) :
    Commute (hoppingTerm τ) (symTotal Λ a) := by
  rw [hoppingTerm_eq_bil, sym_total_eq_bil]
  refine sym_commute_of_bil ?_
  ext ⟨k, σ⟩ ⟨l, ρ⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [of_apply]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single k]
  · simp [Finset.sum_ite_eq, mul_comm]
  · intro m _ hm
    simp [Ne.symm hm]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

theorem sym_siteNum_commute (x : Λ) (a : Fin 3) : Commute (siteNum x) (symTotal Λ a) := by
  rw [siteNum_eq_bil, sym_total_eq_bil]
  refine sym_commute_of_bil ?_
  ext ⟨k, σ⟩ ⟨l, ρ⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (k, σ),
    Finset.sum_eq_single (l, ρ)]
  · by_cases hkl : k = l
    · subst hkl
      simp [mul_comm]
    · simp [hkl]
  · intro m _ hm
    simp [Ne.symm hm]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

/-- The Hubbard Hamiltonian commutes with the total spin. -/
theorem sym_hubbard_commute (τ : Λ → Λ → ℝ) (u : ℝ) (a : Fin 3) :
    Commute (hubbard τ u) (symTotal Λ a) := by
  refine (sym_hopping_commute τ a).add_left (Commute.smul_left (Commute.smul_left ?_ _) _)
  refine Commute.sum_left _ _ _ fun x _ => ?_
  exact ((sym_siteNum_commute x a).sub_left (Commute.one_left _)).pow_left 2

theorem sym_total_stag (ε : Λ → ℝ) :
    (symTotal Λ 2 * symStag ε 0 - symStag ε 0 * symTotal Λ 2 = Complex.I • symStag ε 1) ∧
    (symTotal Λ 2 * symStag ε 1 - symStag ε 1 * symTotal Λ 2 = -(Complex.I • symStag ε 0)) ∧
    (symTotal Λ 0 * symStag ε 1 - symStag ε 1 * symTotal Λ 0 = Complex.I • symStag ε 2) ∧
    (symTotal Λ 0 * symStag ε 2 - symStag ε 2 * symTotal Λ 0 = -(Complex.I • symStag ε 1)) := by
  have expand : ∀ (a b c : Fin 3) (z : ℂ),
      (∀ x y : Λ, spinOp x a * spinOp y b - spinOp y b * spinOp x a =
        if x = y then z • spinOp x c else 0) →
      symTotal Λ a * symStag ε b - symStag ε b * symTotal Λ a = z • symStag ε c := by
    intro a b c z h
    rw [symTotal, symStag, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm,
      ← Finset.sum_sub_distrib, symStag, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    calc ∑ x, (spinOp x a * ((ε y : ℂ) • spinOp y b) - ((ε y : ℂ) • spinOp y b) * spinOp x a)
        = ∑ x, (ε y : ℂ) • (if x = y then z • spinOp x c else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h]
      _ = z • (ε y : ℂ) • spinOp y c := by
          rw [← Finset.smul_sum, Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ _),
            smul_comm]
  have flip : ∀ (a b c : Fin 3), (∀ x y : Λ, spinOp x a * spinOp y b - spinOp y b * spinOp x a =
        if x = y then Complex.I • spinOp x c else 0) →
      ∀ x y : Λ, spinOp x b * spinOp y a - spinOp y a * spinOp x b =
        if x = y then (-Complex.I) • spinOp x c else 0 := by
    intro a b c h x y
    rw [← neg_sub, h y x]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), neg_zero]
  refine ⟨expand 2 0 1 _ fun x y => (sym_spin_commutator x y).2.2, ?_,
    expand 0 1 2 _ fun x y => (sym_spin_commutator x y).1, ?_⟩
  · rw [← neg_smul]
    exact expand 2 1 0 _ (flip 1 2 0 fun x y => (sym_spin_commutator x y).2.1)
  · rw [← neg_smul]
    exact expand 0 2 1 _ (flip 2 0 1 fun x y => (sym_spin_commutator x y).2.2)

/-- In the Gibbs state the three components of the weighted spin have the same second moment. -/
theorem sym_second_moments (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (u β : ℝ) :
    expect β (hubbard τ u) (symStag ε 0 * symStag ε 0) =
      expect β (hubbard τ u) (symStag ε 2 * symStag ε 2) ∧
    expect β (hubbard τ u) (symStag ε 1 * symStag ε 1) =
      expect β (hubbard τ u) (symStag ε 2 * symStag ε 2) := by
  obtain ⟨h20, h21, h01, h02⟩ := sym_total_stag ε
  have leibniz : ∀ T A B : FockOp Λ,
      T * (A * B) - A * B * T = (T * A - A * T) * B + A * (T * B - B * T) := by
    intro T A B
    noncomm_ring
  have e1 : expect β (hubbard τ u) (symStag ε 1 * symStag ε 1) =
      expect β (hubbard τ u) (symStag ε 0 * symStag ε 0) := by
    have h := expect_commutator β (sym_hubbard_commute τ u 2) (symStag ε 0 * symStag ε 1)
    rw [leibniz, h20, h21, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg,
      expect_sub, expect_smul, expect_smul, ← mul_sub] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  have e2 : expect β (hubbard τ u) (symStag ε 2 * symStag ε 2) =
      expect β (hubbard τ u) (symStag ε 1 * symStag ε 1) := by
    have h := expect_commutator β (sym_hubbard_commute τ u 0) (symStag ε 1 * symStag ε 2)
    rw [leibniz, h01, h02, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg,
      expect_sub, expect_smul, expect_smul, ← mul_sub] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  exact ⟨(e2.trans e1).symm, e2.symm⟩

/-- The total third spin component has mean zero in the Gibbs state. -/
theorem sym_total_mean (τ : Λ → Λ → ℝ) (u β : ℝ) :
    expect β (hubbard τ u) (symTotal Λ 2) = 0 := by
  have h01 := (sym_total_stag (fun _ : Λ => (1 : ℝ))).2.2.1
  have hone : ∀ a, symStag (fun _ : Λ => (1 : ℝ)) a = symTotal Λ a := by
    intro a
    simp [symStag, symTotal]
  rw [hone, hone] at h01
  have h := expect_commutator β (sym_hubbard_commute τ u 0) (symTotal Λ 1)
  rw [h01, expect_smul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- The order parameter in terms of the weighted spin. -/
theorem sym_orderQ (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (U T : ℝ) :
    orderQ ε τ U T = ((Fintype.card Λ : ℂ) ^ 2)⁻¹ *
      ∑ a, expect T⁻¹ (hubbard τ U) (symStag ε a * symStag ε a) := by
  rw [orderQ]
  congr 1
  simp only [spinCorr, ← expect_smul, ← expect_sum]
  congr 1
  simp only [symStag, Finset.sum_mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  rfl

/-- Three times the third second moment gives the order parameter. -/
theorem sym_orderQ_three (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (U T : ℝ) :
    orderQ ε τ U T = ((Fintype.card Λ : ℂ) ^ 2)⁻¹ *
      (3 * expect T⁻¹ (hubbard τ U) (symStag ε 2 * symStag ε 2)) := by
  rw [sym_orderQ, Fin.sum_univ_three, (sym_second_moments ε τ U T⁻¹).1,
    (sym_second_moments ε τ U T⁻¹).2]
  ring

end ThermalHubbard
