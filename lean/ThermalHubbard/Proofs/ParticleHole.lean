-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.Car
public import ThermalHubbard.Proofs.GibbsBasic

/-!
# Particle-hole transformations of any set of modes, with any signs
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem ph_cre_conjTranspose (k : Mode Λ) : (cre k)ᴴ = ann k := by
  rw [cre, conjTranspose_conjTranspose]

theorem ph_ann_sq (k : Mode Λ) : ann k * ann k = 0 := by
  have h := sec_1_1_car_ann_proof k k
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem ph_cre_sq (k : Mode Λ) : cre k * cre k = 0 := by
  have h := car_cre k k
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem ph_ann_cre (k : Mode Λ) : ann k * cre k = 1 - cre k * ann k := by
  have h := sec_1_1_car_mixed_proof k k
  rw [ite_eq_left rfl] at h
  exact eq_sub_of_add_eq h

theorem ph_ann_cre_ne {k l : Mode Λ} (hkl : k ≠ l) : ann k * cre l = -(cre l * ann k) := by
  have h := sec_1_1_car_mixed_proof k l
  rw [ite_eq_right hkl] at h
  exact eq_neg_of_add_eq_zero_left h

theorem ph_ann_ann (k l : Mode Λ) : ann k * ann l = -(ann l * ann k) :=
  eq_neg_of_add_eq_zero_left (sec_1_1_car_ann_proof k l)

theorem ph_cre_cre (k l : Mode Λ) : cre k * cre l = -(cre l * cre k) :=
  eq_neg_of_add_eq_zero_left (car_cre k l)

/-- The self-adjoint unitary `c_m + c_m†`. -/
noncomputable def phFlip (m : Mode Λ) : FockOp Λ := ann m + cre m

theorem phFlip_conjTranspose (m : Mode Λ) : (phFlip m)ᴴ = phFlip m := by
  rw [phFlip, conjTranspose_add, ph_cre_conjTranspose, ← cre, add_comm]

theorem phFlip_sq (m : Mode Λ) : phFlip m * phFlip m = 1 := by
  rw [phFlip, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ph_ann_sq, ph_cre_sq, ph_ann_cre]
  abel

theorem phFlip_ann_self (m : Mode Λ) : phFlip m * ann m * phFlip m = cre m := by
  have h1 : phFlip m * ann m = cre m * ann m := by
    rw [phFlip, Matrix.add_mul, ph_ann_sq, zero_add]
  rw [h1, phFlip, Matrix.mul_add, Matrix.mul_assoc, ph_ann_sq, Matrix.mul_zero, zero_add,
    Matrix.mul_assoc, ph_ann_cre, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ph_cre_sq,
    Matrix.zero_mul, sub_zero]

theorem phFlip_ann_ne {m k : Mode Λ} (hk : k ≠ m) : phFlip m * ann k * phFlip m = -ann k := by
  have h1 : phFlip m * ann k = -(ann k * phFlip m) := by
    rw [phFlip, Matrix.add_mul, Matrix.mul_add, ph_ann_ann m k, ph_ann_cre_ne hk]
    abel
  rw [h1, Matrix.neg_mul, Matrix.mul_assoc, phFlip_sq, Matrix.mul_one]

/-- The gauge transformation `1 - 2 c_m† c_m`, which changes the sign of `c_m` only. -/
noncomputable def phGauge (m : Mode Λ) : FockOp Λ := 1 - (2 : ℂ) • (cre m * ann m)

theorem phGauge_conjTranspose (m : Mode Λ) : (phGauge m)ᴴ = phGauge m := by
  rw [phGauge, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
    ph_cre_conjTranspose, ← cre]
  simp

theorem ph_num_sq (m : Mode Λ) : (cre m * ann m) * (cre m * ann m) = cre m * ann m := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ann m), ph_ann_cre, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, ph_ann_sq, Matrix.mul_zero, sub_zero]

theorem phGauge_sq (m : Mode Λ) : phGauge m * phGauge m = 1 := by
  rw [phGauge, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, ph_num_sq]
  module

theorem ph_num_ann_ne {m k : Mode Λ} (hk : k ≠ m) :
    (cre m * ann m) * ann k = ann k * (cre m * ann m) := by
  rw [Matrix.mul_assoc, ph_ann_ann m k, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ph_ann_cre_ne hk, Matrix.neg_mul]

theorem phGauge_ann_self (m : Mode Λ) : phGauge m * ann m * phGauge m = -ann m := by
  have h1 : phGauge m * ann m = ann m := by
    rw [phGauge, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, ph_ann_sq,
      Matrix.mul_zero, smul_zero, sub_zero]
  have h2 : ann m * (cre m * ann m) = ann m := by
    rw [← Matrix.mul_assoc, ph_ann_cre, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ph_ann_sq,
      Matrix.mul_zero, sub_zero]
  rw [h1, phGauge, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2]
  module

theorem phGauge_ann_ne {m k : Mode Λ} (hk : k ≠ m) : phGauge m * ann k * phGauge m = ann k := by
  have h1 : phGauge m * ann k = ann k * phGauge m := by
    rw [phGauge, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ph_num_ann_ne hk, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul]
  rw [h1, Matrix.mul_assoc, phGauge_sq, Matrix.mul_one]

/-- A unitary that multiplies every `c_k` by the sign `η k`. -/
theorem ph_exists_gauge (s : Finset (Mode Λ)) :
    ∃ W : FockOp Λ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      ∀ k, W * ann k * Wᴴ = if k ∈ s then -ann k else ann k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, fun k => by simp⟩
  | insert m s hm ih =>
    obtain ⟨W, hW, hW', hc⟩ := ih
    refine ⟨W * phGauge m, ?_, ?_, fun k => ?_⟩
    · rw [conjTranspose_mul, phGauge_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (phGauge m),
        phGauge_sq, Matrix.one_mul, hW]
    · rw [conjTranspose_mul, phGauge_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW',
        Matrix.one_mul, phGauge_sq]
    · have hstep : W * phGauge m * ann k * (W * phGauge m)ᴴ
          = W * (phGauge m * ann k * phGauge m) * Wᴴ := by
        rw [conjTranspose_mul, phGauge_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hstep]
      by_cases hk : k = m
      · subst hk
        rw [phGauge_ann_self, Matrix.mul_neg, Matrix.neg_mul, hc, ite_eq_right hm,
          ite_eq_left (Finset.mem_insert_self _ _)]
      · rw [phGauge_ann_ne hk, hc]
        simp [Finset.mem_insert, hk]

/-- A unitary that sends `c_k` to `± c_k†` for `k` in `s`, and to `± c_k` for the other modes, with
any prescribed signs. -/
theorem ph_exists (s : Finset (Mode Λ)) : ∀ η : Mode Λ → ℝ, (∀ k, η k = 1 ∨ η k = -1) →
    ∃ W : FockOp Λ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      ∀ k, W * ann k * Wᴴ = (η k : ℂ) • if k ∈ s then cre k else ann k := by
  induction s using Finset.induction_on with
  | empty =>
    intro η hη
    obtain ⟨W, hW, hW', hc⟩ := ph_exists_gauge (Finset.univ.filter fun k : Mode Λ => η k = -1)
    refine ⟨W, hW, hW', fun k => ?_⟩
    rw [hc]
    rcases hη k with h | h
    · have : ¬((1 : ℝ) = -1) := by norm_num
      simp [h, this]
    · simp [h]
  | insert m s hm ih =>
    intro η hη
    obtain ⟨W, hW, hW', hc⟩ := ih (fun k => if k = m then η k else -η k) (fun k => by
      by_cases hk : k = m
      · simpa [hk] using hη m
      · rcases hη k with h | h <;> simp [hk, h])
    refine ⟨W * phFlip m, ?_, ?_, fun k => ?_⟩
    · rw [conjTranspose_mul, phFlip_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (phFlip m),
        phFlip_sq, Matrix.one_mul, hW]
    · rw [conjTranspose_mul, phFlip_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW',
        Matrix.one_mul, phFlip_sq]
    · have hstep : W * phFlip m * ann k * (W * phFlip m)ᴴ
          = W * (phFlip m * ann k * phFlip m) * Wᴴ := by
        rw [conjTranspose_mul, phFlip_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hstep]
      by_cases hk : k = m
      · subst hk
        have hcre : W * cre k * Wᴴ = (W * ann k * Wᴴ)ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← cre,
            Matrix.mul_assoc]
        rw [phFlip_ann_self, hcre, hc, ite_eq_right hm, ite_eq_left (Finset.mem_insert_self _ _),
          conjTranspose_smul, ← cre]
        simp
      · rw [phFlip_ann_ne hk, Matrix.mul_neg, Matrix.neg_mul, hc]
        by_cases hs : k ∈ s <;> simp [Finset.mem_insert, hk, hs]

/-- Conjugation by a unitary is multiplicative. -/
theorem ph_conj_mul {W : FockOp Λ} (hW' : Wᴴ * W = 1) (A B : FockOp Λ) :
    W * (A * B) * Wᴴ = (W * A * Wᴴ) * (W * B * Wᴴ) := by
  calc W * (A * B) * Wᴴ = W * A * 1 * B * Wᴴ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = (W * A * Wᴴ) * (W * B * Wᴴ) := by rw [← hW']; simp only [Matrix.mul_assoc]

theorem ph_conj_cre (W : FockOp Λ) (k : Mode Λ) : W * cre k * Wᴴ = (W * ann k * Wᴴ)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← cre, Matrix.mul_assoc]

end ThermalHubbard
