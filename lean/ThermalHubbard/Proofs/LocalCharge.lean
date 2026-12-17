-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import ThermalHubbard.Defs.Torus
public import ThermalHubbard.Proofs.Bilinear
public import ThermalHubbard.Proofs.EntropyChannel
public import ThermalHubbard.Proofs.GibbsBasic
public import ThermalHubbard.Proofs.ParticleHole

/-!
# The local charge bound

A state `ρ` is compared with the state in which every site of the region `V` is reset to one
electron with spin up. The reset of a site is the composition of two channels with two Kraus
operators each: the first one fills the mode `(x, 0)`, the second one empties the mode `(x, 1)`. The
reset raises the free energy by at most the entropy term `β⁻¹ |V| log 4` and removes all terms of
the Hamiltonian that touch `V`. A hopping term at a site changes the number of electrons there, so
its expectation is controlled by the charge defect of that site.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

/-! ## Expectations in a positive semidefinite state -/

section Expectation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real part of `Tr(ρ A)`. -/
noncomputable def locEv (ρ A : Matrix n n ℂ) : ℝ := (ρ * A).trace.re

omit [DecidableEq n] in
theorem loc_ev_add (ρ A B : Matrix n n ℂ) : locEv ρ (A + B) = locEv ρ A + locEv ρ B := by
  simp [locEv, Matrix.mul_add]

omit [DecidableEq n] in
theorem loc_ev_sub (ρ A B : Matrix n n ℂ) : locEv ρ (A - B) = locEv ρ A - locEv ρ B := by
  simp [locEv, Matrix.mul_sub]

omit [DecidableEq n] in
theorem loc_ev_neg (ρ A : Matrix n n ℂ) : locEv ρ (-A) = -locEv ρ A := by
  simp [locEv]

omit [DecidableEq n] in
theorem loc_ev_smul (ρ A : Matrix n n ℂ) (r : ℝ) : locEv ρ ((r : ℂ) • A) = r * locEv ρ A := by
  simp [locEv]

omit [DecidableEq n] in
theorem loc_ev_sum {ι : Type*} (ρ : Matrix n n ℂ) (s : Finset ι) (f : ι → Matrix n n ℂ) :
    locEv ρ (∑ i ∈ s, f i) = ∑ i ∈ s, locEv ρ (f i) := by
  simp [locEv, Matrix.mul_sum, trace_sum]

omit [DecidableEq n] in
theorem loc_ev_sq_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A : Matrix n n ℂ) :
    0 ≤ locEv ρ (Aᴴ * A) := by
  have h : (ρ * (Aᴴ * A)).trace = (A * ρ * Aᴴ).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [locEv, h]
  exact (Complex.le_def.mp (hρ.mul_mul_conjTranspose_same A).trace_nonneg).1

omit [DecidableEq n] in
theorem loc_ev_conjTranspose {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A : Matrix n n ℂ) :
    locEv ρ Aᴴ = locEv ρ A := by
  have h : (ρ * Aᴴ).trace = star (ρ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq, trace_mul_comm]
  rw [locEv, h]
  simp [locEv]

omit [DecidableEq n] in
/-- The Cauchy-Schwarz inequality for `(X, Y) ↦ Tr(ρ Xᴴ Y)`, in the form of Young's inequality. -/
theorem loc_young {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (X Y : Matrix n n ℂ) {s : ℝ} (hs : 0 < s) :
    |locEv ρ (Xᴴ * Y)| ≤ (s * locEv ρ (Xᴴ * X) + s⁻¹ * locEv ρ (Yᴴ * Y)) / 2 := by
  have hsym : locEv ρ (Yᴴ * X) = locEv ρ (Xᴴ * Y) := by
    rw [← loc_ev_conjTranspose hρ (Xᴴ * Y), conjTranspose_mul, conjTranspose_conjTranspose]
  have key : ∀ r : ℝ,
      0 ≤ r ^ 2 * locEv ρ (Xᴴ * X) + 2 * r * locEv ρ (Xᴴ * Y) + locEv ρ (Yᴴ * Y) := by
    intro r
    have h := loc_ev_sq_nonneg hρ ((r : ℂ) • X + Y)
    have he : ((r : ℂ) • X + Y)ᴴ * ((r : ℂ) • X + Y) =
        ((r ^ 2 : ℝ) : ℂ) • (Xᴴ * X) + (r : ℂ) • (Xᴴ * Y) + (r : ℂ) • (Yᴴ * X) + Yᴴ * Y := by
      have hstar : star (r : ℂ) = (r : ℂ) := by simp
      rw [conjTranspose_add, conjTranspose_smul, hstar]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      push_cast
      module
    rw [he, loc_ev_add, loc_ev_add, loc_ev_add, loc_ev_smul, loc_ev_smul, loc_ev_smul, hsym] at h
    linarith
  have h1 := key s
  have h2 := key (-s)
  have e : (s * locEv ρ (Xᴴ * X) + s⁻¹ * locEv ρ (Yᴴ * Y)) / 2 =
      (s ^ 2 * locEv ρ (Xᴴ * X) + locEv ρ (Yᴴ * Y)) / (2 * s) := by
    field_simp
  rw [e, abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith

/-- `X` is a contraction, in the weak form `Tr(ρ Xᴴ X) ≤ Tr ρ` for all positive semidefinite `ρ`. -/
def LocContr (X : Matrix n n ℂ) : Prop :=
  ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → locEv ρ (Xᴴ * X) ≤ locEv ρ 1

theorem loc_contr_of_sq {X B : Matrix n n ℂ} (h : 1 - Xᴴ * X = Bᴴ * B) : LocContr X := by
  intro ρ hρ
  have h0 := loc_ev_sq_nonneg hρ B
  rw [← h, loc_ev_sub] at h0
  linarith

theorem loc_contr_mul {X Y : Matrix n n ℂ} (hX : LocContr X) (hY : LocContr Y) :
    LocContr (X * Y) := by
  intro ρ hρ
  have h1 := hX _ (hρ.mul_mul_conjTranspose_same Y)
  have e1 : locEv (Y * ρ * Yᴴ) (Xᴴ * X) = locEv ρ ((X * Y)ᴴ * (X * Y)) := by
    rw [locEv, locEv, conjTranspose_mul,
      show Y * ρ * Yᴴ * (Xᴴ * X) = Y * (ρ * (Yᴴ * Xᴴ * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : locEv (Y * ρ * Yᴴ) 1 = locEv ρ (Yᴴ * Y) := by
    rw [locEv, locEv, Matrix.mul_one, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [e1, e2] at h1
  exact h1.trans (hY ρ hρ)

theorem loc_contr_ev {ρ X : Matrix n n ℂ} (hρ : IsDensity ρ) (hX : LocContr X) :
    locEv ρ (Xᴴ * X) ≤ 1 := by
  have h1 : locEv ρ 1 = 1 := by simp [locEv, hρ.trace_eq_one]
  exact h1 ▸ hX ρ hρ.posSemidef

end Expectation

/-! ## The reset of one mode -/

/-- The channel with the Kraus operators `cᴴ c` and `cᴴ`. For `c = c_m` it fills the mode `m`, and
for `c = c_m†` it empties the mode. -/
theorem loc_mode_reset {n : Type*} [Fintype n] [DecidableEq n] (c ρ : Matrix n n ℂ)
    (hc : c * c = 0) (hc' : c * cᴴ + cᴴ * c = 1) (hρ : IsDensity ρ) :
    ∃ σ : Matrix n n ℂ, IsDensity σ ∧ entropy ρ ≤ entropy σ + Real.log 2 ∧
      (∀ A, Commute c A → Commute cᴴ A → (σ * A).trace = (ρ * A).trace) ∧
      ∀ A, c * A * cᴴ = 0 → (σ * A).trace = 0 := by
  have hccc : c * cᴴ * c = c := by
    rw [eq_sub_of_add_eq hc', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hc, Matrix.mul_zero,
      sub_zero]
  have hK : ∑ k, ((![cᴴ * c, cᴴ] : Fin 2 → Matrix n n ℂ) k)ᴴ *
      (![cᴴ * c, cᴴ] : Fin 2 → _) k = 1 := by
    rw [Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show cᴴ * c * (cᴴ * c) = cᴴ * (c * cᴴ * c) by simp only [Matrix.mul_assoc], hccc, add_comm]
    exact hc'
  have hσ := kraus_isDensity _ hK ρ hρ
  have hS := entropy_le_kraus _ hK ρ hρ
  have htr : ∀ A, ((∑ k, (![cᴴ * c, cᴴ] : Fin 2 → Matrix n n ℂ) k * ρ *
      ((![cᴴ * c, cᴴ] : Fin 2 → _) k)ᴴ) * A).trace =
        (ρ * (cᴴ * (c * A * cᴴ) * c + c * A * cᴴ)).trace := by
    intro A
    rw [Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add]
    congr 1
    · rw [show cᴴ * c * ρ * (cᴴ * c) * A = (cᴴ * c) * (ρ * (cᴴ * c * A)) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    · rw [show cᴴ * ρ * c * A = cᴴ * (ρ * (c * A)) by simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
  refine ⟨_, hσ, by simpa using hS, fun A h1 h2 => ?_, fun A h => ?_⟩
  · rw [htr]
    have e1 : c * A * cᴴ = c * cᴴ * A := by rw [Matrix.mul_assoc, ← h2.eq, Matrix.mul_assoc]
    have e2 : cᴴ * (c * A * cᴴ) * c = cᴴ * c * A := by
      rw [e1, Matrix.mul_assoc, Matrix.mul_assoc (c * cᴴ), ← h1.eq, ← Matrix.mul_assoc (c * cᴴ),
        hccc, Matrix.mul_assoc]
    rw [e2, e1, ← Matrix.add_mul, add_comm, hc', Matrix.one_mul]
  · rw [htr, h]
    simp

section Fock

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-! ## Algebra of the modes -/

theorem loc_ann_conjTranspose (m : Mode Λ) : (ann m)ᴴ = cre m := rfl

theorem loc_ann_commute_hop {m k : Mode Λ} (l : Mode Λ) (hk : m ≠ k) :
    Commute (ann m) (cre k * ann l) := by
  rw [commute_iff_eq, ← Matrix.mul_assoc, ph_ann_cre_ne hk, Matrix.neg_mul, Matrix.mul_assoc,
    ph_ann_ann m l, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

theorem loc_cre_commute_hop {m l : Mode Λ} (k : Mode Λ) (hl : m ≠ l) :
    Commute (cre m) (cre k * ann l) := by
  have h := congrArg conjTranspose (loc_ann_commute_hop k hl).eq
  simp only [conjTranspose_mul, ph_cre_conjTranspose, loc_ann_conjTranspose] at h
  exact h.symm

theorem loc_ann_hop_cre {m k l : Mode Λ} (hkl : k ≠ l) (h : k = m ∨ l = m) :
    ann m * (cre k * ann l) * cre m = 0 := by
  rcases h with rfl | rfl
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ph_ann_cre_ne hkl.symm, Matrix.mul_neg,
      ← Matrix.mul_assoc (cre k), ph_cre_sq]
    simp
  · rw [← Matrix.mul_assoc, ph_ann_cre_ne hkl.symm, Matrix.neg_mul, Matrix.mul_assoc (cre k),
      ph_ann_sq]
    simp

theorem loc_cre_hop_ann {m k l : Mode Λ} (h : k = m ∨ l = m) :
    cre m * (cre k * ann l) * ann m = 0 := by
  rcases h with rfl | rfl
  · rw [← Matrix.mul_assoc, ph_cre_sq]
    simp
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ph_ann_sq]
    simp

theorem loc_ann_commute_defect {m : Mode Λ} {y : Λ} (h : y ≠ m.1) :
    Commute (ann m) (defect y) := by
  have hne : ∀ s, m ≠ (y, s) := fun s e => h (by rw [e])
  exact (((loc_ann_commute_hop _ (hne 0)).add_right
    (loc_ann_commute_hop _ (hne 1))).sub_right (Commute.one_right _)).pow_right 2

theorem loc_cre_commute_defect {m : Mode Λ} {y : Λ} (h : y ≠ m.1) :
    Commute (cre m) (defect y) := by
  have hne : ∀ s, m ≠ (y, s) := fun s e => h (by rw [e])
  exact (((loc_cre_commute_hop _ (hne 0)).add_right
    (loc_cre_commute_hop _ (hne 1))).sub_right (Commute.one_right _)).pow_right 2

theorem loc_num_comm (x : Λ) : (cre (x, 1) * ann (x, 1)) * (cre (x, 0) * ann (x, 0)) =
    (cre (x, 0) * ann (x, 0)) * (cre (x, 1) * ann (x, 1)) := by
  have hne : ((x, 0) : Mode Λ) ≠ (x, 1) := by simp
  exact (((loc_cre_commute_hop _ hne).mul_left (loc_ann_commute_hop _ hne)).eq).symm

/-- The defect is the sum of the projections to an empty site and to a doubly occupied site. -/
theorem loc_defect_eq (x : Λ) : defect x =
    ann (x, 0) * cre (x, 0) +
      cre (x, 1) * ann (x, 1) * ((2 : ℂ) • (cre (x, 0) * ann (x, 0)) - 1) := by
  have h0 := ph_num_sq (x, 0)
  have h1 := ph_num_sq (x, 1)
  have hc := loc_num_comm x
  rw [defect, siteNum, modeNum, modeNum, ph_ann_cre]
  generalize cre (x, 0) * ann (x, 0) = p at *
  generalize cre (x, 1) * ann (x, 1) = q at *
  rw [sq]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, h0, h1, hc]
  module

theorem loc_charge_cube (x : Λ) : (siteNum x - 1) * defect x = siteNum x - 1 := by
  have h0 := ph_num_sq (x, 0)
  have h1 := ph_num_sq (x, 1)
  have hc := loc_num_comm x
  rw [loc_defect_eq, siteNum, modeNum, modeNum, ph_ann_cre]
  generalize cre (x, 0) * ann (x, 0) = p at *
  generalize cre (x, 1) * ann (x, 1) = q at *
  have h2 : p * (p * q) = p * q := by rw [← Matrix.mul_assoc, h0]
  have h3 : q * (p * q) = p * q := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, h1]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, h0, h1, hc, h2, h3]
  module

theorem loc_charge_cube' (x : Λ) : defect x * (siteNum x - 1) = siteNum x - 1 := by
  have h := loc_charge_cube x
  rw [defect] at h ⊢
  rw [← pow_succ, pow_succ', h]

theorem loc_defect_isHermitian (x : Λ) : (defect x)ᴴ = defect x := by
  rw [defect, conjTranspose_pow, conjTranspose_sub, (siteNum_isHermitian x).eq, conjTranspose_one]

theorem loc_defect_sq (x : Λ) : defect x * defect x = defect x := by
  have hd : defect x = (siteNum x - 1) * (siteNum x - 1) := sq _
  nth_rewrite 1 [hd]
  rw [Matrix.mul_assoc, loc_charge_cube, ← hd]

/-! ## The reset of a region -/

theorem loc_site_reset (x : Λ) (ρ : FockOp Λ) (hρ : IsDensity ρ) :
    ∃ σ : FockOp Λ, IsDensity σ ∧ entropy ρ ≤ entropy σ + Real.log 4 ∧
      (σ * defect x).trace = 0 ∧
      (∀ y, y ≠ x → (σ * defect y).trace = (ρ * defect y).trace) ∧
      (∀ (y z : Λ) (s : Fin 2), y ≠ x → z ≠ x →
        (σ * (cre (y, s) * ann (z, s))).trace = (ρ * (cre (y, s) * ann (z, s))).trace) ∧
      ∀ (y z : Λ) (s : Fin 2), y ≠ z → (y = x ∨ z = x) →
        (σ * (cre (y, s) * ann (z, s))).trace = 0 := by
  have hcar : ∀ m : Mode Λ, ann m * cre m + cre m * ann m = 1 := fun m => by
    rw [ph_ann_cre, sub_add_cancel]
  obtain ⟨ω, hω, hSω, hω1, hω2⟩ := loc_mode_reset (ann (x, 0)) ρ (ph_ann_sq _) (hcar _) hρ
  obtain ⟨σ, hσ, hSσ, hσ1, hσ2⟩ := loc_mode_reset (cre (x, 1)) ω (ph_cre_sq _)
    (by rw [ph_cre_conjTranspose, add_comm]; exact hcar _) hω
  simp only [loc_ann_conjTranspose] at hω1 hω2
  simp only [ph_cre_conjTranspose] at hσ1 hσ2
  have h10 : ((x, 1) : Mode Λ) ≠ (x, 0) := by simp
  refine ⟨σ, hσ, ?_, ?_, fun y hy => ?_, fun y z s hy hz => ?_, fun y z s hyz hx => ?_⟩
  · have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  · have hhole : ann (x, 0) * cre (x, 0) = 1 - cre (x, 0) * ann (x, 0) := ph_ann_cre _
    have e1 : (σ * (ann (x, 0) * cre (x, 0))).trace = 0 := by
      rw [hσ1, hω2]
      · rw [← Matrix.mul_assoc, ph_ann_sq]
        simp
      · rw [hhole]
        exact (Commute.one_right _).sub_right (loc_cre_commute_hop _ h10)
      · rw [hhole]
        exact (Commute.one_right _).sub_right (loc_ann_commute_hop _ h10)
    have e2 : (σ * (cre (x, 1) * ann (x, 1) *
        ((2 : ℂ) • (cre (x, 0) * ann (x, 0)) - 1))).trace = 0 := by
      refine hσ2 _ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ph_cre_sq]
      simp
    rw [loc_defect_eq, Matrix.mul_add, trace_add, e1, e2, add_zero]
  · rw [hσ1 _ (loc_cre_commute_defect hy) (loc_ann_commute_defect hy),
      hω1 _ (loc_ann_commute_defect hy) (loc_cre_commute_defect hy)]
  · have hne : ∀ (w : Λ) (s' : Fin 2), w ≠ x → ((x, s') : Mode Λ) ≠ (w, s) := fun w s' hw e =>
      hw (congrArg Prod.fst e).symm
    rw [hσ1 _ (loc_cre_commute_hop _ (hne z 1 hz)) (loc_ann_commute_hop _ (hne y 1 hy)),
      hω1 _ (loc_ann_commute_hop _ (hne y 0 hy)) (loc_cre_commute_hop _ (hne z 0 hz))]
  · have hmode : ((y, s) : Mode Λ) ≠ (z, s) := fun e => hyz (congrArg Prod.fst e)
    fin_cases s
    · have hne : ∀ w : Λ, ((x, 1) : Mode Λ) ≠ (w, 0) := fun w e => by simp at e
      exact (hσ1 _ (loc_cre_commute_hop _ (hne z)) (loc_ann_commute_hop _ (hne y))).trans
        (hω2 _ (loc_ann_hop_cre hmode (by simpa using hx)))
    · exact hσ2 _ (loc_cre_hop_ann (by simpa using hx))

/-- The reset of all sites of a region `V`. -/
theorem loc_region_reset (ρ : FockOp Λ) (hρ : IsDensity ρ) (V : Finset Λ) :
    ∃ σ : FockOp Λ, IsDensity σ ∧ entropy ρ ≤ entropy σ + V.card * Real.log 4 ∧
      (∀ x ∈ V, (σ * defect x).trace = 0) ∧
      (∀ x, x ∉ V → (σ * defect x).trace = (ρ * defect x).trace) ∧
      (∀ (y z : Λ) (s : Fin 2), y ∉ V → z ∉ V →
        (σ * (cre (y, s) * ann (z, s))).trace = (ρ * (cre (y, s) * ann (z, s))).trace) ∧
      ∀ (y z : Λ) (s : Fin 2), y ≠ z → (y ∈ V ∨ z ∈ V) →
        (σ * (cre (y, s) * ann (z, s))).trace = 0 := by
  induction V using Finset.induction_on with
  | empty => exact ⟨ρ, hρ, by simp, by simp, by simp, by simp, by simp⟩
  | insert x V hx ih =>
    obtain ⟨ω, hω, hS, h1, h2, h3, h4⟩ := ih
    obtain ⟨σ, hσ, hS', h1', h2', h3', h4'⟩ := loc_site_reset x ω hω
    refine ⟨σ, hσ, ?_, fun y hy => ?_, fun y hy => ?_, fun y z s hy hz => ?_,
      fun y z s hyz hV => ?_⟩
    · rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
    · by_cases hyx : y = x
      · rw [hyx, h1']
      · rw [h2' y hyx, h1 y ((Finset.mem_insert.mp hy).resolve_left hyx)]
    · rw [Finset.mem_insert, not_or] at hy
      rw [h2' y hy.1, h2 y hy.2]
    · rw [Finset.mem_insert, not_or] at hy hz
      rw [h3' y z s hy.1 hz.1, h3 y z s hy.2 hz.2]
    · by_cases hyzx : y = x ∨ z = x
      · exact h4' y z s hyz hyzx
      · have hyzx' := not_or.mp hyzx
        rw [h3' y z s hyzx'.1 hyzx'.2, h4 y z s hyz]
        simpa [Finset.mem_insert, hyzx'.1, hyzx'.2] using hV

/-! ## The expectation of a hopping term -/

theorem loc_contr_ann (m : Mode Λ) : LocContr (ann m) := by
  have h : 1 - (ann m)ᴴ * ann m = (cre m)ᴴ * cre m := by
    rw [ph_cre_conjTranspose, ph_ann_cre, ← cre]
  exact loc_contr_of_sq h

theorem loc_contr_cre (m : Mode Λ) : LocContr (cre m) := by
  have h : 1 - (cre m)ᴴ * cre m = (ann m)ᴴ * ann m := by
    rw [ph_cre_conjTranspose, ph_ann_cre, ← cre, sub_sub_cancel]
  exact loc_contr_of_sq h

theorem loc_contr_single (x : Λ) : LocContr (1 - defect x) := by
  have h : 1 - (1 - defect x)ᴴ * (1 - defect x) = (defect x)ᴴ * defect x := by
    rw [conjTranspose_sub, conjTranspose_one, loc_defect_isHermitian, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, loc_defect_sq]
    abel
  exact loc_contr_of_sq h

/-- A hop between `x` and another site changes the number of electrons at `x` by one. -/
theorem loc_siteNum_hop {x y z : Λ} (s : Fin 2) (hyz : y ≠ z) (hx : y = x ∨ z = x) :
    ∃ e : ℂ, e ≠ 0 ∧ siteNum x * (cre (y, s) * ann (z, s)) - (cre (y, s) * ann (z, s)) * siteNum x =
      e • (cre (y, s) * ann (z, s)) := by
  have h : siteNum x * (cre (y, s) * ann (z, s)) - (cre (y, s) * ann (z, s)) * siteNum x =
      (cre (x, 0) * ann (x, 0) * (cre (y, s) * ann (z, s))
        - cre (y, s) * ann (z, s) * (cre (x, 0) * ann (x, 0)))
      + (cre (x, 1) * ann (x, 1) * (cre (y, s) * ann (z, s))
        - cre (y, s) * ann (z, s) * (cre (x, 1) * ann (x, 1))) := by
    rw [siteNum, modeNum, modeNum]
    noncomm_ring
  rw [h, car_hop_commutator, car_hop_commutator]
  rcases hx with rfl | rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    fin_cases s <;> simp [hyz]
  · refine ⟨-1, by simp, ?_⟩
    fin_cases s <;> simp [hyz.symm]

/-- A hop at `x` has no matrix elements between states with one electron at `x`. -/
theorem loc_single_hop_single {x y z : Λ} (s : Fin 2) (hyz : y ≠ z) (hx : y = x ∨ z = x) :
    (1 - defect x) * (cre (y, s) * ann (z, s)) * (1 - defect x) = 0 := by
  obtain ⟨e, he, h⟩ := loc_siteNum_hop s hyz hx
  have h1 : (1 - defect x) * siteNum x = 1 - defect x := by
    have := loc_charge_cube' x
    rw [Matrix.mul_sub, Matrix.mul_one] at this
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add.mp this]
    abel
  have h2 : siteNum x * (1 - defect x) = 1 - defect x := by
    have := loc_charge_cube x
    rw [Matrix.sub_mul, Matrix.one_mul] at this
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add.mp this]
    abel
  generalize cre (y, s) * ann (z, s) = A at *
  have h3 : e • ((1 - defect x) * A * (1 - defect x)) = 0 := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
    generalize 1 - defect x = P at *
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (A * siteNum x),
      Matrix.mul_assoc A, h2, ← Matrix.mul_assoc, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left he

theorem loc_hop_bound {ρ : FockOp Λ} (hρ : IsDensity ρ) {x y z : Λ} (s : Fin 2) (hyz : y ≠ z)
    (hx : y = x ∨ z = x) {r : ℝ} (hr : 0 < r) :
    |locEv ρ (cre (y, s) * ann (z, s))| ≤ r * locEv ρ (defect x) + r⁻¹ := by
  have h0 := loc_single_hop_single s hyz hx
  have hA : LocContr (cre (y, s) * ann (z, s)) := loc_contr_mul (loc_contr_cre _) (loc_contr_ann _)
  have hA' : LocContr (cre (y, s) * ann (z, s))ᴴ := by
    rw [conjTranspose_mul, ph_cre_conjTranspose, ← cre]
    exact loc_contr_mul (loc_contr_cre _) (loc_contr_ann _)
  generalize cre (y, s) * ann (z, s) = A at *
  have hP : (1 - defect x)ᴴ = 1 - defect x := by
    rw [conjTranspose_sub, conjTranspose_one, loc_defect_isHermitian]
  have hdec : A = (defect x)ᴴ * A + (Aᴴ * (1 - defect x))ᴴ * defect x := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hP, loc_defect_isHermitian]
    have e : A = defect x * A + (1 - defect x) * A * defect x
        + (1 - defect x) * A * (1 - defect x) := by noncomm_ring
    rw [h0, add_zero] at e
    exact e
  have hdd : (defect x)ᴴ * defect x = defect x := by rw [loc_defect_isHermitian, loc_defect_sq]
  have y1 := loc_young hρ.posSemidef (defect x) A hr
  have y2 := loc_young hρ.posSemidef (defect x) (Aᴴ * (1 - defect x)) hr
  have c1 := loc_contr_ev hρ hA
  have c2 := loc_contr_ev hρ (loc_contr_mul hA' (loc_contr_single x))
  have hsym : locEv ρ ((Aᴴ * (1 - defect x))ᴴ * defect x) =
      locEv ρ ((defect x)ᴴ * (Aᴴ * (1 - defect x))) := by
    rw [← loc_ev_conjTranspose hρ.posSemidef, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hdd] at y1 y2
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have d1 := mul_le_mul_of_nonneg_left c1 hr'.le
  have d2 := mul_le_mul_of_nonneg_left c2 hr'.le
  have habs : |locEv ρ A| ≤ |locEv ρ ((defect x)ᴴ * A)|
      + |locEv ρ ((defect x)ᴴ * (Aᴴ * (1 - defect x)))| := by
    conv_lhs => rw [hdec, loc_ev_add, hsym]
    exact abs_add_le _ _
  linarith

theorem loc_ev_defect_nonneg {ρ : FockOp Λ} (hρ : IsDensity ρ) (x : Λ) :
    0 ≤ locEv ρ (defect x) := by
  have h := loc_ev_sq_nonneg hρ.posSemidef (defect x)
  rwa [loc_defect_isHermitian, loc_defect_sq] at h

theorem loc_ev_hubbard (ρ : FockOp Λ) (τ : Λ → Λ → ℝ) (u : ℝ) :
    locEv ρ (hubbard τ u) = u / 2 * ∑ x, locEv ρ (defect x)
      - ∑ y, ∑ z, τ y z * ∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s)) := by
  have hD : (u : ℂ) • defectSum (Λ := Λ) = ((u / 2 : ℝ) : ℂ) • ∑ x : Λ, defect x := by
    rw [defectSum, smul_smul]
    congr 1
    push_cast
    ring
  rw [hubbard, loc_ev_add, hD, loc_ev_smul, loc_ev_sum, hoppingTerm, loc_ev_neg, loc_ev_sum]
  simp only [loc_ev_sum, loc_ev_smul, Finset.mul_sum]
  ring

/-- The energy that is released by the reset of `V`, for any symmetric bound `g` on the strengths
with at most `G` in every row. -/
theorem loc_energy_bound {ρ σ : FockOp Λ} (hρ : IsDensity ρ) (V : Finset Λ)
    (h1 : ∀ x ∈ V, (σ * defect x).trace = 0)
    (h2 : ∀ x, x ∉ V → (σ * defect x).trace = (ρ * defect x).trace)
    (h3 : ∀ (y z : Λ) (s : Fin 2), y ∉ V → z ∉ V →
        (σ * (cre (y, s) * ann (z, s))).trace = (ρ * (cre (y, s) * ann (z, s))).trace)
    (h4 : ∀ (y z : Λ) (s : Fin 2), y ≠ z → (y ∈ V ∨ z ∈ V) →
        (σ * (cre (y, s) * ann (z, s))).trace = 0)
    (τ g : Λ → Λ → ℝ) (u G r : ℝ) (hr : 0 < r) (hτ0 : ∀ y, τ y y = 0)
    (hτg : ∀ y z, |τ y z| ≤ g y z) (hg : ∀ y z, g y z = g z y) (hG : ∀ y, ∑ z, g y z ≤ G) :
    u / 2 * ∑ x ∈ V, locEv ρ (defect x)
        - 4 * G * ∑ x ∈ V, (r * locEv ρ (defect x) + r⁻¹) ≤
      locEv ρ (hubbard τ u) - locEv σ (hubbard τ u) := by
  classical
  have hg0 : ∀ y z, 0 ≤ g y z := fun y z => (abs_nonneg _).trans (hτg y z)
  set b : Λ → ℝ := fun x => if x ∈ V then 2 * (r * locEv ρ (defect x) + r⁻¹) else 0 with hb
  have hpos : ∀ x, 0 ≤ 2 * (r * locEv ρ (defect x) + r⁻¹) := fun x => by
    have := loc_ev_defect_nonneg hρ x
    positivity
  have hb0 : ∀ x, 0 ≤ b x := fun x => by
    rw [hb]
    dsimp only
    split_ifs
    · exact hpos x
    · exact le_rfl
  -- the interaction
  have hD : ∑ x, locEv ρ (defect x) - ∑ x, locEv σ (defect x) = ∑ x ∈ V, locEv ρ (defect x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ V)]
    · exact Finset.sum_congr rfl fun x hx => by simp [locEv, h1 x hx]
    · intro x _ hx
      simp [locEv, h2 x hx]
  -- one bond
  have hbond : ∀ y z, τ y z * ∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s))
      - τ y z * ∑ s : Fin 2, locEv σ (cre (y, s) * ann (z, s)) ≤ g y z * b y + g y z * b z := by
    intro y z
    have hR : 0 ≤ g y z * b y + g y z * b z :=
      add_nonneg (mul_nonneg (hg0 y z) (hb0 y)) (mul_nonneg (hg0 y z) (hb0 z))
    by_cases hyz : y = z
    · rw [hyz] at hR ⊢
      rw [hτ0, zero_mul, zero_mul, sub_zero]
      exact hR
    by_cases hV : y ∈ V ∨ z ∈ V
    · have hσ0 : ∑ s : Fin 2, locEv σ (cre (y, s) * ann (z, s)) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [locEv, h4 y z s hyz hV]
      have hsum : ∀ x, (y = x ∨ z = x) → |∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s))| ≤
          2 * (r * locEv ρ (defect x) + r⁻¹) := by
        intro x hx
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun s _ => loc_hop_bound hρ s hyz hx hr).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have hle : |∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s))| ≤ b y + b z := by
        rcases hV with h | h
        · refine (hsum y (Or.inl rfl)).trans ?_
          have : b y = 2 * (r * locEv ρ (defect y) + r⁻¹) := by simp [hb, h]
          have := hb0 z
          linarith
        · refine (hsum z (Or.inr rfl)).trans ?_
          have : b z = 2 * (r * locEv ρ (defect z) + r⁻¹) := by simp [hb, h]
          have := hb0 y
          linarith
      rw [hσ0, mul_zero, sub_zero, ← mul_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hτg y z) hle (abs_nonneg _) (hg0 y z)
    · have hV' := not_or.mp hV
      have : ∑ s : Fin 2, locEv σ (cre (y, s) * ann (z, s)) =
          ∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s)) :=
        Finset.sum_congr rfl fun s _ => by simp [locEv, h3 y z s hV'.1 hV'.2]
      rw [this, sub_self]
      exact hR
  have hsum1 : ∑ y, ∑ z, g y z * b y ≤ G * ∑ y, b y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hG y) (hb0 y)
  have hsum2 : ∑ y, ∑ z, g y z * b z ≤ G * ∑ y, b y := by
    rw [Finset.sum_comm]
    simpa only [hg] using hsum1
  have hbV : ∑ y, b y = 2 * ∑ x ∈ V, (r * locEv ρ (defect x) + r⁻¹) := by
    rw [Finset.mul_sum, hb, Finset.sum_ite_mem, Finset.univ_inter]
  have hhop : ∑ y, ∑ z, τ y z * ∑ s : Fin 2, locEv ρ (cre (y, s) * ann (z, s))
      - ∑ y, ∑ z, τ y z * ∑ s : Fin 2, locEv σ (cre (y, s) * ann (z, s)) ≤
        G * ∑ y, b y + G * ∑ y, b y := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans ?_ (add_le_add hsum1 hsum2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => hbond y z
  rw [hbV] at hhop
  rw [loc_ev_hubbard, loc_ev_hubbard, ← hD]
  linarith

end Fock

/-! ## The torus -/

section Torus

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
theorem loc_adj_symm {x y : Torus d L} (h : Adj x y) : Adj y x := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

omit [NeZero L] in
theorem loc_adj_irrefl (hL : 4 ≤ L) (x : Torus d L) : ¬Adj x x := by
  have : Fact (1 < L) := ⟨by omega⟩
  rintro ⟨i, h | h⟩ <;>
  · have h1 := congrFun h i
    simp at h1

open Classical in
/-- Every site has at most `2 d` neighbours. -/
theorem loc_degree (y : Torus d L) : ∑ z, (if Adj y z then (1 : ℝ) else 0) ≤ 2 * d := by
  have h : ∀ z, (if Adj y z then (1 : ℝ) else 0) ≤
      ∑ i : Fin d, ((if z = y + Pi.single i 1 then (1 : ℝ) else 0)
        + if z = y - Pi.single i 1 then (1 : ℝ) else 0) := by
    intro z
    have hnn : ∀ i : Fin d, (0 : ℝ) ≤ (if z = y + Pi.single i 1 then (1 : ℝ) else 0)
        + if z = y - Pi.single i 1 then (1 : ℝ) else 0 := fun i => by positivity
    split_ifs with hA
    · obtain ⟨i, hi⟩ := hA
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i))
      rcases hi with hi | hi
      · rw [ite_eq_left hi]
        have : (0 : ℝ) ≤ if z = y - Pi.single i 1 then (1 : ℝ) else 0 := by positivity
        linarith
      · rw [ite_eq_left (show z = y - Pi.single i 1 from eq_sub_of_add_eq hi.symm)]
        have : (0 : ℝ) ≤ if z = y + Pi.single i 1 then (1 : ℝ) else 0 := by positivity
        linarith
    · exact Finset.sum_nonneg fun i _ => hnn i
  refine (Finset.sum_le_sum fun z _ => h z).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

end Torus

theorem lemma_2_2_1_proof (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L →
    ∀ (ε t U β : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 ≤ ε → ε ≤ 1 / 20 → 0 < t → 0 < U →
      NearUniform ε t τ → 1 ≤ β * (t ^ 2 / U) →
      ∀ ρ : FockOp (Torus d L), IsDensity ρ → ∀ V : Finset (Torus d L),
        U / 4 * ∑ x ∈ V, (ρ * defect x).trace.re ≤
          β⁻¹ * relEntropy ρ (gibbs β (hubbard (onBonds τ) U)) + C * (t ^ 2 / U) * V.card := by
  classical
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨1024 * ((d : ℝ) + 1) ^ 2 + Real.log 4, by positivity, ?_⟩
  intro L _ _ hL4 ε t U β τ hε0 hε ht hU hτ hβJ ρ hρ V
  have hJ : 0 < t ^ 2 / U := by positivity
  have hβ : 0 < β := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hJ.le
    linarith
  have hsymm : ∀ x y, onBonds τ x y = onBonds τ y x := fun x y => by
    have : Adj x y ↔ Adj y x := ⟨loc_adj_symm, loc_adj_symm⟩
    simp only [onBonds, this, hτ.1 x y]
  have hH := hubbard_isHermitian (onBonds τ) hsymm U
  obtain ⟨σ, hσ, hS, h1, h2, h3, h4⟩ := loc_region_reset ρ hρ V
  have hfree := free_energy_min β hβ (hubbard (onBonds τ) U) ρ σ hH hρ hσ
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the parameter in Young's inequality
  set r : ℝ := U / (64 * (d + 1) * t) with hr
  have hr0 : 0 < r := by positivity
  have hen := loc_energy_bound hρ V h1 h2 h3 h4 (onBonds τ)
    (fun y z => 2 * t * if Adj y z then (1 : ℝ) else 0) U (4 * (d + 1) * t) r hr0
    (fun y => by simp [onBonds, loc_adj_irrefl hL4 y])
    (fun y z => by
      dsimp only [onBonds]
      split_ifs with hA
      · have h := hτ.2 y z hA
        rw [abs_le]
        constructor <;> nlinarith
      · simp)
    (fun y z => by
      have : Adj y z ↔ Adj z y := ⟨loc_adj_symm, loc_adj_symm⟩
      simp only [this])
    (fun y => by
      rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (loc_degree y) (show 0 ≤ 2 * t by positivity)
      linarith)
  have hV0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hβinv : β⁻¹ ≤ t ^ 2 / U := by
    rw [inv_le_iff_one_le_mul₀ hβ]
    linarith
  have hent : β⁻¹ * entropy ρ ≤ β⁻¹ * entropy σ + t ^ 2 / U * (V.card * Real.log 4) := by
    have e1 := mul_le_mul_of_nonneg_left hS (inv_pos.mpr hβ).le
    have e2 := mul_le_mul_of_nonneg_right hβinv (show 0 ≤ V.card * Real.log 4 by positivity)
    rw [mul_add] at e1
    linarith
  have hsumr : ∑ x ∈ V, (r * locEv ρ (defect x) + r⁻¹) =
      r * ∑ x ∈ V, locEv ρ (defect x) + V.card * r⁻¹ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have e1 : 4 * (4 * ((d : ℝ) + 1) * t) * r = U / 4 := by
    rw [hr]
    field_simp
    norm_num
  have e2 : 4 * (4 * ((d : ℝ) + 1) * t) * r⁻¹ = 1024 * ((d : ℝ) + 1) ^ 2 * (t ^ 2 / U) := by
    rw [hr]
    field_simp
    norm_num
  have e3 : 4 * (4 * ((d : ℝ) + 1) * t) * ∑ x ∈ V, (r * locEv ρ (defect x) + r⁻¹) =
      U / 4 * ∑ x ∈ V, locEv ρ (defect x)
        + 1024 * ((d : ℝ) + 1) ^ 2 * (t ^ 2 / U) * V.card := by
    rw [hsumr, ← e1, ← e2]
    ring
  rw [e3] at hen
  change U / 4 * ∑ x ∈ V, locEv ρ (defect x) ≤ _
  change (locEv ρ (hubbard (onBonds τ) U) - β⁻¹ * entropy ρ)
    - (locEv σ (hubbard (onBonds τ) U) - β⁻¹ * entropy σ) ≤ _ at hfree
  linarith

end ThermalHubbard
