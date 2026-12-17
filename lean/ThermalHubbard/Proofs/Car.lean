-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Defs.Fock

/-!
# The canonical anticommutation relations

The proofs compare matrix entries. Multiplication by `ann l` or `cre l` from the right evaluates the
left factor at `S.erase l` or `insert l S`, with a Jordan-Wigner sign. For `k ≠ l` exactly one of the
two modes comes before the other, so exactly one of the two signs changes when the order of the
operators is changed.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
theorem car_modeRank_injective : Function.Injective (modeRank (Λ := Λ)) := by
  rintro ⟨x, σ⟩ ⟨y, σ'⟩ h
  simp only [modeRank] at h
  have hσ := σ.isLt
  have hσ' := σ'.isLt
  have h1 : (Fintype.equivFin Λ x : ℕ) = Fintype.equivFin Λ y := by omega
  have h2 : (σ : ℕ) = σ' := by omega
  exact Prod.ext ((Fintype.equivFin Λ).injective (Fin.ext h1)) (Fin.ext h2)

omit [DecidableEq Λ] in
theorem car_jwSign_mul_self (m : Mode Λ) (S : Finset (Mode Λ)) :
    jwSign m S * jwSign m S = 1 := by
  rw [jwSign, ← mul_pow]
  simp

omit [DecidableEq Λ] in
theorem car_star_jwSign (m : Mode Λ) (S : Finset (Mode Λ)) : star (jwSign m S) = jwSign m S := by
  simp [jwSign]

theorem car_jwSign_insert_self (m : Mode Λ) (S : Finset (Mode Λ)) :
    jwSign m (insert m S) = jwSign m S := by
  simp [jwSign, Finset.filter_insert]

theorem car_jwSign_erase_self (m : Mode Λ) (S : Finset (Mode Λ)) :
    jwSign m (S.erase m) = jwSign m S := by
  by_cases hm : m ∈ S
  · rw [← car_jwSign_insert_self m (S.erase m), Finset.insert_erase hm]
  · rw [Finset.erase_eq_of_notMem hm]

/-- Adding an unoccupied mode `l` changes the sign of `k` if `l` comes before `k`. -/
theorem car_jwSign_insert (k l : Mode Λ) (S : Finset (Mode Λ)) (hl : l ∉ S) :
    jwSign k (insert l S) = if modeRank l < modeRank k then -jwSign k S else jwSign k S := by
  unfold jwSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hl]), pow_succ]
    ring
  · rfl

/-- Removing an occupied mode `l` changes the sign of `k` if `l` comes before `k`. -/
theorem car_jwSign_erase (k l : Mode Λ) (S : Finset (Mode Λ)) (hl : l ∈ S) :
    jwSign k (S.erase l) = if modeRank l < modeRank k then -jwSign k S else jwSign k S := by
  have h := car_jwSign_insert k l (S.erase l) (Finset.notMem_erase l S)
  rw [Finset.insert_erase hl] at h
  rw [h]
  split_ifs <;> simp

theorem car_cre_apply (m : Mode Λ) (S' S : Finset (Mode Λ)) :
    cre m S' S = if m ∉ S ∧ S' = insert m S then jwSign m S else 0 := by
  have hiff : (m ∈ S' ∧ S = S'.erase m) ↔ (m ∉ S ∧ S' = insert m S) := by
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨Finset.notMem_erase m S', (Finset.insert_erase hm).symm⟩
    · rintro ⟨hm, rfl⟩
      exact ⟨Finset.mem_insert_self m S, (Finset.erase_insert hm).symm⟩
  rw [cre, conjTranspose_apply, ann]
  simp only [hiff]
  split_ifs with h
  · rw [car_star_jwSign, h.2, car_jwSign_insert_self]
  · simp

theorem car_mul_ann_apply (M : FockOp Λ) (l : Mode Λ) (S' S : Finset (Mode Λ)) :
    (M * ann l) S' S = if l ∈ S then M S' (S.erase l) * jwSign l S else 0 := by
  rw [mul_apply]
  by_cases hl : l ∈ S <;> simp [ann, hl]

theorem car_mul_cre_apply (M : FockOp Λ) (l : Mode Λ) (S' S : Finset (Mode Λ)) :
    (M * cre l) S' S = if l ∉ S then M S' (insert l S) * jwSign l S else 0 := by
  rw [mul_apply]
  by_cases hl : l ∈ S <;> simp [car_cre_apply, hl]

omit [DecidableEq Λ] in
theorem car_rank_lt_or_lt {k l : Mode Λ} (h : k ≠ l) :
    (modeRank k < modeRank l ∧ ¬modeRank l < modeRank k) ∨
      (modeRank l < modeRank k ∧ ¬modeRank k < modeRank l) := by
  have := car_modeRank_injective.ne h
  omega

theorem sec_1_1_car_ann_proof (k l : Mode Λ) : ann k * ann l + ann l * ann k = 0 := by
  ext S' S
  rw [Matrix.add_apply, car_mul_ann_apply, car_mul_ann_apply, Matrix.zero_apply]
  by_cases hkl : k = l
  · subst hkl
    simp [ann]
  by_cases hk : k ∈ S
  swap
  · simp [ann, hk]
  by_cases hl : l ∈ S
  swap
  · simp [ann, hl]
  have hlk : l ≠ k := Ne.symm hkl
  simp only [ann, hk, hl, ite_true, Finset.mem_erase, ne_eq, hkl, hlk, not_false_eq_true, true_and,
    Finset.erase_right_comm (a := l) (b := k), car_jwSign_erase k l S hl, car_jwSign_erase l k S hk]
  rcases car_rank_lt_or_lt hkl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ite_true, ite_false] <;>
    split_ifs <;> ring

theorem sec_1_1_car_mixed_proof (k l : Mode Λ) :
    ann k * cre l + cre l * ann k = if k = l then 1 else 0 := by
  ext S' S
  rw [Matrix.add_apply, car_mul_ann_apply, car_mul_cre_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, one_apply]
    by_cases hk : k ∈ S
    · simp only [hk, not_true_eq_false, ite_false, ite_true, zero_add, car_cre_apply,
        Finset.notMem_erase, not_false_eq_true, true_and, Finset.insert_erase hk,
        car_jwSign_erase_self]
      split_ifs <;> simp [car_jwSign_mul_self]
    · simp only [hk, not_false_eq_true, ite_false, ite_true, add_zero, ann,
        Finset.mem_insert_self, true_and, Finset.erase_insert hk, car_jwSign_insert_self]
      split_ifs <;> simp [car_jwSign_mul_self]
  rw [ite_eq_right hkl, Matrix.zero_apply]
  have hlk : l ≠ k := Ne.symm hkl
  by_cases hk : k ∈ S
  swap
  · simp [ann, hk, hkl]
  by_cases hl : l ∈ S
  · simp [car_cre_apply, hl, hlk]
  simp only [ann, car_cre_apply, hk, hl, ite_true, Finset.mem_insert, Finset.mem_erase, hkl,
    not_false_eq_true, true_and, and_false, or_true, Finset.erase_insert_of_ne hlk,
    car_jwSign_erase l k S hk, car_jwSign_insert k l S hl]
  rcases car_rank_lt_or_lt hkl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ite_true, ite_false] <;>
    split_ifs <;> ring

theorem car_cre (k l : Mode Λ) : cre k * cre l + cre l * cre k = 0 := by
  have h := congrArg conjTranspose (sec_1_1_car_ann_proof l k)
  rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at h

end ThermalHubbard
