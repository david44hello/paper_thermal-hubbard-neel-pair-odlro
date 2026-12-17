-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import ThermalHubbard.Defs.Spin
public import ThermalHubbard.Proofs.Car

/-!
# The spin space as the singly occupied subspace of the Fock space

The number operators are diagonal in the occupation basis. A product `c_k† c_l` moves one particle,
so it changes the number of particles at each site in a fixed way. All statements below follow from
these two facts, and from the fact that the sign of the mode `(x, s x)` in the configuration `s`
depends only on `x`.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The occupied modes of a spin configuration: one mode `(x, s x)` at every site `x`. -/
def occ (s : Λ → Fin 2) : Finset (Mode Λ) := Finset.univ.image fun x => (x, s x)

/-- The isometry from the spin space onto the singly occupied subspace of the Fock space. -/
noncomputable def embed (Λ : Type*) [Fintype Λ] [DecidableEq Λ] : Matrix (Finset (Mode Λ)) (Λ → Fin 2) ℂ := fun S s =>
  if S = occ s then 1 else 0

/-! ### The occupied sets of spin configurations -/

theorem emb_mem_occ (s : Λ → Fin 2) (x : Λ) (σ : Fin 2) : (x, σ) ∈ occ s ↔ s x = σ := by
  simp [occ]

theorem emb_occ_injective : Function.Injective (occ (Λ := Λ)) := by
  intro s s' h
  funext x
  have hx : (x, s x) ∈ occ s' := h ▸ (emb_mem_occ s x (s x)).2 rfl
  exact ((emb_mem_occ s' x (s x)).1 hx).symm

/-- The number of occupied modes at the site `z`. -/
def emb_count (z : Λ) (S : Finset (Mode Λ)) : ℤ := ∑ m ∈ S, if m.1 = z then 1 else 0

theorem emb_count_eq (z : Λ) (S : Finset (Mode Λ)) :
    emb_count z S = (if (z, 0) ∈ S then 1 else 0) + (if (z, 1) ∈ S then 1 else 0) := by
  have h : emb_count z S = ∑ m : Mode Λ, if m ∈ S then (if m.1 = z then 1 else 0) else 0 := by
    rw [emb_count, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · rw [Fin.sum_univ_two]
    simp
  · intro x _ hx
    simp [hx]
  · simp

theorem emb_count_occ (z : Λ) (s : Λ → Fin 2) : emb_count z (occ s) = 1 := by
  rw [emb_count_eq]
  simp only [emb_mem_occ]
  generalize s z = σ
  fin_cases σ <;> simp

theorem emb_exists_occ (S : Finset (Mode Λ)) (h : ∀ z, emb_count z S = 1) : ∃ s, S = occ s := by
  refine ⟨fun z => if (z, 0) ∈ S then 0 else 1, ?_⟩
  ext ⟨z, σ⟩
  rw [emb_mem_occ]
  have hz := h z
  rw [emb_count_eq] at hz
  by_cases h0 : (z, 0) ∈ S <;> by_cases h1 : (z, 1) ∈ S <;> fin_cases σ <;> simp_all

omit [Fintype Λ] in
theorem emb_count_erase (z : Λ) (m : Mode Λ) (S : Finset (Mode Λ)) (hm : m ∈ S) :
    emb_count z S = emb_count z (S.erase m) + if m.1 = z then 1 else 0 := by
  rw [emb_count, emb_count, Finset.sum_erase_add _ _ hm]

/-! ### Matrix elements -/

omit [DecidableEq Λ] in
theorem emb_jwSign_sq (k : Mode Λ) (S : Finset (Mode Λ)) : jwSign k S * jwSign k S = 1 := by
  simp [jwSign, ← mul_pow]

theorem emb_cre_apply (k : Mode Λ) (S' S : Finset (Mode Λ)) :
    cre k S' S = if k ∈ S' ∧ S = S'.erase k then jwSign k S' else 0 := by
  simp only [cre, conjTranspose_apply, ann]
  split_ifs <;> simp [jwSign]

theorem emb_hop_apply (k l : Mode Λ) (S' S : Finset (Mode Λ)) :
    (cre k * ann l) S' S =
      if l ∈ S ∧ k ∈ S' ∧ S'.erase k = S.erase l then jwSign k S' * jwSign l S else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (S'.erase k)]
  · simp only [emb_cre_apply, ann]
    by_cases hl : l ∈ S <;> by_cases hk : k ∈ S' <;> simp [hl, hk]
  · intro R _ hR
    simp [emb_cre_apply, hR]
  · simp

/-- A product `c_k† c_l` changes the number of particles at each site in a fixed way. -/
theorem emb_hop_count (k l : Mode Λ) (S' S : Finset (Mode Λ)) (h : (cre k * ann l) S' S ≠ 0)
    (z : Λ) : emb_count z S' =
      emb_count z S + (if k.1 = z then 1 else 0) - (if l.1 = z then 1 else 0) := by
  rw [emb_hop_apply] at h
  have hc := (ite_ne_right_iff.1 h).1
  rw [emb_count_erase z k S' hc.2.1, emb_count_erase z l S hc.1, hc.2.2]
  ring

theorem emb_mul_embed_apply (M : FockOp Λ) (S : Finset (Mode Λ)) (s : Λ → Fin 2) :
    (M * embed Λ) S s = M S (occ s) := by
  simp [Matrix.mul_apply, embed]

theorem emb_conj_apply (M : FockOp Λ) (s' s : Λ → Fin 2) :
    ((embed Λ)ᴴ * M * embed Λ) s' s = M (occ s') (occ s) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [emb_mul_embed_apply, conjTranspose_apply, embed]
  rw [Finset.sum_eq_single (occ s')]
  · simp
  · intro R _ hR
    simp [hR]
  · simp

/-! ### The diagonal operators -/

theorem emb_modeNum (k : Mode Λ) :
    modeNum k = diagonal fun S : Finset (Mode Λ) => if k ∈ S then (1 : ℂ) else 0 := by
  ext S' S
  rw [modeNum, emb_hop_apply, Matrix.diagonal_apply]
  by_cases hS : S' = S
  · subst hS
    simp [emb_jwSign_sq]
  · rw [ite_eq_right hS, ite_eq_right]
    rintro ⟨hl, hk, he⟩
    exact hS (by rw [← Finset.insert_erase hk, he, Finset.insert_erase hl])

theorem emb_siteNum (x : Λ) :
    siteNum x = diagonal fun S : Finset (Mode Λ) => (emb_count x S : ℂ) := by
  rw [siteNum, emb_modeNum, emb_modeNum, diagonal_add]
  congr 1
  funext S
  rw [emb_count_eq]
  push_cast
  rfl

/-- The sum over the sites of the squared charge, an integer. -/
def emb_charge (S : Finset (Mode Λ)) : ℤ := ∑ z : Λ, (emb_count z S - 1) ^ 2

theorem emb_defectSum :
    defectSum (Λ := Λ) = diagonal fun S : Finset (Mode Λ) => (1 / 2 : ℂ) * (emb_charge S : ℂ) := by
  have hd : ∀ x : Λ, defect x =
      diagonal fun S : Finset (Mode Λ) => ((emb_count x S : ℂ) - 1) ^ 2 := by
    intro x
    rw [defect, emb_siteNum, ← diagonal_one, diagonal_sub, diagonal_pow]
    rfl
  ext S' S
  rw [defectSum, Matrix.smul_apply, Matrix.sum_apply]
  simp only [hd, Matrix.diagonal_apply]
  by_cases hS : S' = S
  · simp [hS, emb_charge]
  · simp [hS]

theorem emb_charge_occ (s : Λ → Fin 2) : emb_charge (occ s) = 0 := by
  simp [emb_charge, emb_count_occ]

theorem emb_one_le_charge (S : Finset (Mode Λ)) (h : ¬∃ s, S = occ s) : 1 ≤ emb_charge S := by
  have hz : ∃ z, emb_count z S ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact h (emb_exists_occ S hcon)
  obtain ⟨z, hz⟩ := hz
  have h1 : 0 < (emb_count z S - 1) ^ 2 := by
    have : emb_count z S - 1 ≠ 0 := sub_ne_zero.2 hz
    positivity
  have h2 : (emb_count z S - 1) ^ 2 ≤ emb_charge S :=
    Finset.single_le_sum (f := fun z => (emb_count z S - 1) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  omega

theorem embed_isometry : (embed Λ)ᴴ * embed Λ = 1 := by
  ext s' s
  have h := emb_conj_apply (1 : FockOp Λ) s' s
  rw [Matrix.mul_one] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp only [emb_occ_injective.eq_iff]

theorem siteNum_mul_embed (x : Λ) : siteNum x * embed Λ = embed Λ := by
  ext S s
  rw [emb_siteNum, diagonal_mul, embed]
  split_ifs with h
  · simp [h, emb_count_occ]
  · simp

theorem defectSum_mul_embed : defectSum (Λ := Λ) * embed Λ = 0 := by
  ext S s
  rw [emb_defectSum, diagonal_mul, embed, Matrix.zero_apply]
  split_ifs with h
  · simp [h, emb_charge_occ]
  · simp

open Classical in
theorem emb_range_proj : embed Λ * (embed Λ)ᴴ =
    diagonal fun S : Finset (Mode Λ) => if ∃ s, S = occ s then (1 : ℂ) else 0 := by
  ext S' S
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [conjTranspose_apply, embed]
  by_cases h : ∃ s, S' = occ s
  · obtain ⟨s, rfl⟩ := h
    rw [Finset.sum_eq_single s]
    · by_cases hS : S = occ s
      · simp [hS]
      · simp [hS, Ne.symm hS]
    · intro r _ hr
      simp [emb_occ_injective.eq_iff, Ne.symm hr]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro r _
      rw [ite_eq_right fun hr => h ⟨r, hr⟩, zero_mul]

theorem defectSum_gap :
    (defectSum - (1 / 2 : ℂ) • (1 - embed Λ * (embed Λ)ᴴ)).PosSemidef := by
  classical
  rw [emb_defectSum, emb_range_proj, ← diagonal_one, diagonal_sub, ← diagonal_smul, diagonal_sub]
  refine PosSemidef.diagonal fun S => ?_
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    simp [emb_charge_occ]
  · have h1 : (1 : ℝ) ≤ (emb_charge S : ℝ) := by exact_mod_cast emb_one_le_charge S h
    have h2 : (1 / 2 : ℂ) * (emb_charge S : ℂ) - 1 / 2 * (1 - 0) =
        ((1 / 2 * ((emb_charge S : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, Complex.zero_le_real]
    linarith

/-! ### The spin operators -/

/-- The sign of the mode `(x, s x)` in the configuration `s` depends only on `x`. -/
theorem emb_jwSign_occ (x : Λ) (s : Λ → Fin 2) :
    jwSign (x, s x) (occ s) =
      (-1) ^ (Finset.univ.filter fun z => Fintype.equivFin Λ z < Fintype.equivFin Λ x).card := by
  have hset : ((occ s).filter fun k => modeRank k < modeRank (x, s x)) =
      (Finset.univ.filter fun z => Fintype.equivFin Λ z < Fintype.equivFin Λ x).image
        fun z => (z, s z) := by
    ext ⟨z, ρ⟩
    rw [Finset.mem_filter, emb_mem_occ, Finset.mem_image]
    have hz := (s z).isLt
    have hx := (s x).isLt
    constructor
    · rintro ⟨rfl, hlt⟩
      refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩, rfl⟩
      have hzx : z ≠ x := by
        rintro rfl
        exact lt_irrefl _ hlt
      have hne : (Fintype.equivFin Λ z : ℕ) ≠ Fintype.equivFin Λ x := fun h =>
        hzx ((Fintype.equivFin Λ).injective (Fin.ext h))
      dsimp only [modeRank] at hlt
      rw [Fin.lt_def]
      omega
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwz
      have hlt := (Finset.mem_filter.1 hw).2
      rw [Fin.lt_def] at hlt
      refine ⟨rfl, ?_⟩
      dsimp only [modeRank]
      omega
  rw [jwSign, hset, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h]

theorem emb_occ_update (x : Λ) (σ : Fin 2) (s : Λ → Fin 2) (S : Finset (Mode Λ)) :
    ((x, σ) ∈ S ∧ S.erase (x, σ) = (occ s).erase (x, s x)) ↔ S = occ (Function.update s x σ) := by
  have key : insert (x, σ) ((occ s).erase (x, s x)) = occ (Function.update s x σ) := by
    ext ⟨z, ρ⟩
    simp only [Finset.mem_insert, Finset.mem_erase, emb_mem_occ, Prod.mk.injEq, ne_eq]
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self, true_and]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact h.symm
        · exact absurd h'.symm h
      · exact fun h => Or.inl h.symm
    · simp [hz]
  constructor
  · rintro ⟨h, he⟩
    rw [← key, ← he, Finset.insert_erase h]
  · rintro rfl
    refine ⟨(emb_mem_occ _ _ _).2 (Function.update_self ..), ?_⟩
    rw [← key, Finset.erase_insert]
    simp only [Finset.mem_erase, emb_mem_occ, ne_eq, Prod.mk.injEq, true_and, not_and]
    exact fun h h' => h h'.symm

theorem emb_onsite_apply (x : Λ) (σ σ' : Fin 2) (S : Finset (Mode Λ)) (s : Λ → Fin 2) :
    (cre (x, σ) * ann (x, σ')) S (occ s) =
      if s x = σ' then (if S = occ (Function.update s x σ) then 1 else 0) else 0 := by
  rw [emb_hop_apply]
  simp only [emb_mem_occ]
  by_cases hσ : s x = σ'
  · subst hσ
    simp only [true_and, emb_occ_update, ite_true]
    split_ifs with h
    · have h1 := emb_jwSign_occ x (Function.update s x σ)
      rw [Function.update_self] at h1
      rw [h, h1, emb_jwSign_occ, ← mul_pow]
      simp
    · rfl
  · simp [hσ]

theorem emb_siteSpin_apply (x : Λ) (a : Fin 3) (s' s : Λ → Fin 2) :
    siteSpin x a s' s = ∑ σ : Fin 2,
      if s' = Function.update s x σ then (1 / 2 : ℂ) * pauli a σ (s x) else 0 := by
  have hiff : ∀ σ, s' = Function.update s x σ ↔ (∀ y, y ≠ x → s' y = s y) ∧ s' x = σ := by
    intro σ
    rw [Function.eq_update_iff, and_comm]
  rw [siteSpin]
  by_cases h : ∀ y, y ≠ x → s' y = s y
  · rw [ite_eq_left h, Finset.sum_eq_single (s' x)]
    · rw [ite_eq_left ((hiff _).2 ⟨h, rfl⟩)]
    · intro σ _ hσ
      exact ite_eq_right fun hs => hσ ((hiff σ).1 hs).2.symm
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro σ _
    exact ite_eq_right fun hs => h ((hiff σ).1 hs).1

theorem spinOp_mul_embed (x : Λ) (a : Fin 3) :
    spinOp x a * embed Λ = embed Λ * siteSpin x a := by
  ext S s
  rw [emb_mul_embed_apply, Matrix.mul_apply, spinOp]
  simp only [Matrix.smul_apply, Matrix.sum_apply, emb_onsite_apply, emb_siteSpin_apply, embed,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Λ → Fin 2)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (s x), Finset.sum_eq_single (Function.update s x σ)]
  · simp only [ite_true]
    ring
  · intro r _ hr
    simp [hr]
  · simp
  · intro ρ _ hρ
    simp [Ne.symm hρ]
  · simp

/-! ### The hopping operators -/

theorem embed_hop_embed (x y : Λ) (hxy : x ≠ y) (σ : Fin 2) :
    (embed Λ)ᴴ * (cre (x, σ) * ann (y, σ)) * embed Λ = 0 := by
  ext s' s
  rw [emb_conj_apply, Matrix.zero_apply]
  by_contra h
  have hc := emb_hop_count _ _ _ _ h x
  simp [emb_count_occ, Ne.symm hxy] at hc

theorem defectSum_mul_hop_embed (x y : Λ) (hxy : x ≠ y) (σ : Fin 2) :
    defectSum * (cre (x, σ) * ann (y, σ) * embed Λ) = cre (x, σ) * ann (y, σ) * embed Λ := by
  ext S s
  rw [emb_defectSum, diagonal_mul, emb_mul_embed_apply]
  by_cases h : (cre (x, σ) * ann (y, σ)) S (occ s) = 0
  · rw [h, mul_zero]
  · have hq : emb_charge S = 2 := by
      have hz : ∀ z, (emb_count z S - 1) ^ 2 =
          (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
        intro z
        rw [emb_hop_count _ _ _ _ h z, emb_count_occ]
        by_cases hx : x = z <;> by_cases hy : y = z
        · exact absurd (hx.trans hy.symm) hxy
        all_goals simp [hx, hy]
      simp [emb_charge, hz, Finset.sum_add_distrib]
    rw [hq]
    norm_num

set_option linter.unusedVariables false in
-- The hypothesis `hxy'` is not needed.
theorem embed_hop_hop_embed (x y x' y' : Λ) (hxy : x ≠ y) (hxy' : x' ≠ y') (σ σ' : Fin 2)
    (h : ¬(x' = y ∧ y' = x)) :
    (embed Λ)ᴴ * ((cre (x, σ) * ann (y, σ)) * (cre (x', σ') * ann (y', σ'))) * embed Λ = 0 := by
  ext s' s
  rw [emb_conj_apply, Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_contra hne
  have h1 := emb_hop_count _ _ _ _ (left_ne_zero_of_mul hne)
  have h2 := emb_hop_count _ _ _ _ (right_ne_zero_of_mul hne)
  refine h ⟨?_, ?_⟩
  · have hy1 := h1 y
    have hy2 := h2 y
    rw [emb_count_occ] at hy1 hy2
    by_contra hx
    simp only [hxy, hx, ite_true, ite_false] at hy1 hy2
    split_ifs at hy2 <;> omega
  · have hx1 := h1 x
    have hx2 := h2 x
    rw [emb_count_occ] at hx1 hx2
    by_contra hy
    simp only [Ne.symm hxy, hy, ite_true, ite_false] at hx1 hx2
    split_ifs at hx2 <;> omega

end ThermalHubbard
