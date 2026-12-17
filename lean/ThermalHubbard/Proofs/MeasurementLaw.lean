-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Pi
public import ThermalHubbard.Defs.Measurement
public import ThermalHubbard.Proofs.Bilinear
public import ThermalHubbard.Proofs.GibbsBasic
public import ThermalHubbard.Proofs.SphereMoments
public import ThermalHubbard.Proofs.SpinSymmetry

/-!
# The law of the product measurement

The density `1 + 2 ε_x n · S_x` at one site is a sum of squares, and densities at different sites
commute, so the product density is positive semidefinite. The product is affine in every direction
`n_x`. An induction over the sites reduces its integrals to the first and second moments of the
uniform measure on the sphere. The results are that the law is a probability measure, and the second
moment of the average of the recorded vectors.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix MeasureTheory
open scoped ComplexOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Spin operators at different sites commute. -/
theorem law_spin_commute {x y : Λ} (hxy : x ≠ y) (a b : Fin 3) :
    Commute (spinOp x a) (spinOp y b) := by
  rw [spinOp_eq_bil, spinOp_eq_bil]
  refine sym_commute_of_bil ?_
  exact (sym_mat_mul_ne hxy a b).trans (sym_mat_mul_ne hxy.symm b a).symm

theorem law_effect_commute (ε : Λ → ℝ) {x y : Λ} (hxy : x ≠ y) (m n : Sphere) :
    Commute (siteEffect ε x m) (siteEffect ε y n) := by
  have h : Commute (∑ a : Fin 3, ((m : Space) a : ℂ) • spinOp x a)
      (∑ a : Fin 3, ((n : Space) a : ℂ) • spinOp y a) :=
    Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      ((law_spin_commute hxy a b).smul_left _).smul_right _
  exact (Commute.one_left _).add_left
    (((Commute.one_right _).add_right ((h.smul_left _).smul_right _)))

/-! ### Positivity of the density at one site -/

/-- A row of a `2 × 2` matrix applied to the two annihilation operators of a site. -/
noncomputable def lawRow (x : Λ) (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) : FockOp Λ :=
  ∑ l, P k l • ann (x, l)

theorem law_row_left (x : Λ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k, (lawRow x P k)ᴴ * lawRow x P k =
      ∑ l, ∑ l', (Pᴴ * P) l l' • (cre (x, l) * ann (x, l')) := by
  simp only [lawRow, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul_sum, smul_mul_smul_comm,
    Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul, cre]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem law_row_right (x : Λ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k, lawRow x P k * (lawRow x P k)ᴴ =
      (Pᴴ * P).trace • 1 - ∑ l, ∑ l', (Pᴴ * P) l l' • (cre (x, l) * ann (x, l')) := by
  have h : ∀ l l' : Fin 2, ann (x, l) * cre (x, l') =
      (if l = l' then (1 : ℂ) else 0) • (1 : FockOp Λ) - cre (x, l') * ann (x, l) := fun l l' => by
    rw [eq_sub_iff_add_eq, sec_1_1_car_mixed_proof]
    by_cases hl : l = l' <;> simp [hl]
  have h1 : ∑ k, lawRow x P k * (lawRow x P k)ᴴ =
      ∑ l', ∑ l, (Pᴴ * P) l' l • (ann (x, l) * cre (x, l')) := by
    simp only [lawRow, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul_sum,
      smul_mul_smul_comm, Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul, cre]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    simp only [mul_comm]
  rw [h1]
  simp only [h, smul_sub, Finset.sum_sub_distrib]
  congr 1
  simp [Matrix.trace, add_smul]

/-- The `2 × 2` matrix `∑ₐ ε nₐ σᵃ`. -/
noncomputable def lawPauli (e : ℝ) (n : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, ((e * n a : ℝ) : ℂ) • pauli a

theorem law_pauli_eq (e : ℝ) (n : Space) :
    lawPauli e n = !![((e * n 2 : ℝ) : ℂ), ((e * n 0 : ℝ) : ℂ) - ((e * n 1 : ℝ) : ℂ) * Complex.I;
      ((e * n 0 : ℝ) : ℂ) + ((e * n 1 : ℝ) : ℂ) * Complex.I, -((e * n 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lawPauli, Fin.sum_univ_three, pauli]; ring

theorem law_pauli_conjTranspose (e : ℝ) (n : Space) : (lawPauli e n)ᴴ = lawPauli e n := by
  rw [law_pauli_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, sub_eq_add_neg]

theorem law_pauli_sq {e : ℝ} (he : e = 1 ∨ e = -1) (n : Sphere) :
    lawPauli e n * lawPauli e n = 1 := by
  have hn : (n : Space) 0 ^ 2 + (n : Space) 1 ^ 2 + (n : Space) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (n : Space)
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
    linarith
  have hnC : (((n : Space) 0 : ℂ)) ^ 2 + ((n : Space) 1 : ℂ) ^ 2 + ((n : Space) 2 : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at h
    exact h
  have he2 : (e : ℂ) ^ 2 = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have hI := Complex.I_sq
  rw [law_pauli_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_apply, Complex.ofReal_mul,
      ite_true, zero_ne_one, one_ne_zero, ite_false]
  · linear_combination (e : ℂ) ^ 2 * hnC + he2 - (e : ℂ) ^ 2 * ((n : Space) 1 : ℂ) ^ 2 * hI
  · ring
  · ring
  · linear_combination (e : ℂ) ^ 2 * hnC + he2 - (e : ℂ) ^ 2 * ((n : Space) 1 : ℂ) ^ 2 * hI

theorem law_pauli_trace (e : ℝ) (n : Space) : (lawPauli e n).trace = 0 := by
  rw [law_pauli_eq, Matrix.trace_fin_two]
  simp

theorem law_effect_eq_pauli (ε : Λ → ℝ) (x : Λ) (n : Sphere) :
    siteEffect ε x n = 1 + ∑ l, ∑ l', lawPauli (ε x) n l l' • (cre (x, l) * ann (x, l')) := by
  rw [siteEffect]
  congr 1
  simp only [spinOp, lawPauli, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  push_cast
  ring

/-- The density at one site is a sum of squares. -/
theorem law_effect_eq_squares (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x : Λ) (n : Sphere) :
    siteEffect ε x n =
      ∑ k, (lawRow x ((1 / 2 : ℂ) • (1 + lawPauli (ε x) n)) k)ᴴ *
          lawRow x ((1 / 2 : ℂ) • (1 + lawPauli (ε x) n)) k
      + ∑ k, lawRow x ((1 / 2 : ℂ) • (1 - lawPauli (ε x) n)) k *
          (lawRow x ((1 / 2 : ℂ) • (1 - lawPauli (ε x) n)) k)ᴴ := by
  set M := lawPauli (ε x) (n : Space) with hM
  have hH : Mᴴ = M := law_pauli_conjTranspose _ _
  have hS : M * M = 1 := law_pauli_sq (hε x) n
  have hT : M.trace = 0 := law_pauli_trace _ _
  have h1 : ((1 / 2 : ℂ) • (1 + M))ᴴ * ((1 / 2 : ℂ) • (1 + M)) = (1 / 2 : ℂ) • (1 + M) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hH, smul_mul_smul_comm,
      show (1 + M) * (1 + M) = (2 : ℂ) • (1 + M) by
        rw [add_mul, mul_add, mul_add, hS]; simp only [one_mul, mul_one]; module, smul_smul]
    congr 1
    norm_num
  have h2 : ((1 / 2 : ℂ) • (1 - M))ᴴ * ((1 / 2 : ℂ) • (1 - M)) = (1 / 2 : ℂ) • (1 - M) := by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hH, smul_mul_smul_comm,
      show (1 - M) * (1 - M) = (2 : ℂ) • (1 - M) by
        rw [sub_mul, mul_sub, mul_sub, hS]; simp only [one_mul, mul_one]; module, smul_smul]
    congr 1
    norm_num
  have h3 : ((1 / 2 : ℂ) • (1 - M)).trace = 1 := by
    rw [trace_smul, trace_sub, hT, trace_one]
    norm_num
  rw [law_row_left, law_row_right, h1, h2, h3, law_effect_eq_pauli, ← hM, one_smul,
    add_sub_left_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem law_effect_posSemidef (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x : Λ) (n : Sphere) :
    (siteEffect ε x n).PosSemidef := by
  rw [law_effect_eq_squares ε hε x n]
  exact (posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self _).add
    (posSemidef_sum _ fun k _ => posSemidef_self_mul_conjTranspose _)

theorem law_posSemidef_mul {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) : (A * B).PosSemidef := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  exact (h.mul_nonneg hA.nonneg hB.nonneg).posSemidef

theorem law_prod_posSemidef (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (n : Λ → Sphere)
    (l : List Λ) (hl : l.Nodup) : (l.map fun x => siteEffect ε x (n x)).prod.PosSemidef := by
  induction l with
  | nil => simpa using PosSemidef.one
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    refine law_posSemidef_mul (law_effect_posSemidef ε hε x _) (ih hl.2) ?_
    refine Commute.list_prod_right _ _ fun A hA => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hA
    exact law_effect_commute ε (by rintro rfl; exact hl.1 hy) _ _

theorem law_gibbs_posSemidef {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] (β : ℝ)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) : (gibbs β H).PosSemidef :=
  (gibbsWeight_posDef β hH).posSemidef.smul (inv_nonneg.mpr (partitionFn_pos β hH).le)

theorem law_expect_nonneg {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] (β : ℝ)
    {H A : Matrix m m ℂ} (hH : H.IsHermitian) (hA : A.PosSemidef) : 0 ≤ expect β H A := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (law_gibbs_posSemidef β hH).nonneg
  rw [expect, hG, star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (hA.mul_mul_conjTranspose_same G).trace_nonneg

theorem law_density_nonneg (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ) {H : FockOp Λ}
    (hH : H.IsHermitian) (n : Λ → Sphere) : 0 ≤ (expect β H (jointEffect ε n)).re :=
  (Complex.le_def.mp (law_expect_nonneg β hH
    (law_prod_posSemidef ε hε n _ (Finset.nodup_toList _)))).1

/-! ### Integration over the product measure -/

/-- The partial integral of the density at `x` against a function `g` of the direction. -/
noncomputable def lawMean (ε : Λ → ℝ) (x : Λ) (g : Sphere → ℝ) : FockOp Λ :=
  (∫ m, g m ∂sphereProb) • 1 +
    ∑ a : Fin 3, (2 * ε x * ∫ m, g m * (m : Space) a ∂sphereProb) • spinOp x a

theorem law_effect_real (ε : Λ → ℝ) (x : Λ) (m : Sphere) :
    siteEffect ε x m = 1 + ∑ a : Fin 3, (2 * ε x * (m : Space) a) • spinOp x a := by
  rw [siteEffect, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]

theorem law_effect_continuous (ε : Λ → ℝ) (x : Λ) :
    Continuous fun n : Λ → Sphere => siteEffect ε x (n x) := by
  unfold siteEffect
  fun_prop

theorem law_list_continuous (ε : Λ → ℝ) (l : List Λ) (φ : FockOp Λ →ₗ[ℝ] ℝ) :
    Continuous fun n : Λ → Sphere => φ (l.map fun x => siteEffect ε x (n x)).prod :=
  (LinearMap.continuous_of_finiteDimensional φ).comp
    (continuous_list_prod l fun x _ => law_effect_continuous ε x)

theorem law_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem law_integral_list (ε : Λ → ℝ) (l : List Λ) (hl : l.Nodup) :
    ∀ (φ : FockOp Λ →ₗ[ℝ] ℝ) (g : Λ → Sphere → ℝ), (∀ x, Continuous (g x)) →
      ∫ n, (∏ y, g y (n y)) * φ (l.map fun x => siteEffect ε x (n x)).prod
          ∂(Measure.pi fun _ : Λ => sphereProb) =
        (∏ y ∈ Finset.univ \ l.toFinset, ∫ m, g y m ∂sphereProb) *
          φ (l.map fun x => lawMean ε x (g x)).prod := by
  induction l with
  | nil =>
    intro φ g _
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.sdiff_empty]
    rw [integral_mul_const, integral_fintype_prod_eq_prod]
  | cons x l ih =>
    intro φ g hg
    rw [List.nodup_cons] at hl
    have hxl : x ∈ Finset.univ \ l.toFinset := by simp [hl.1]
    have hset : Finset.univ \ (x :: l).toFinset = (Finset.univ \ l.toFinset).erase x := by
      ext y
      simp
    set g' : Fin 3 → Λ → Sphere → ℝ := fun a =>
      Function.update g x fun m => g x m * (m : Space) a with hg'
    set φ' : Fin 3 → FockOp Λ →ₗ[ℝ] ℝ := fun a => φ ∘ₗ LinearMap.mulLeft ℝ (spinOp x a) with hφ'
    have hgc : ∀ a y, Continuous (g' a y) := by
      intro a y
      by_cases hy : y = x
      · subst hy
        simp only [hg', Function.update_self]
        have := hg y
        fun_prop
      · simp only [hg', Function.update_of_ne hy]
        exact hg y
    have hprod : ∀ a (n : Λ → Sphere), ∏ y, g' a y (n y) = (n x : Space) a * ∏ y, g y (n y) := by
      intro a n
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
        ← Finset.mul_prod_erase _ (fun y => g y (n y)) (Finset.mem_univ x)]
      simp only [hg', Function.update_self]
      rw [Finset.prod_congr rfl fun y hy => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]]
      ring
    have hsplit : ∀ n : Λ → Sphere,
        (∏ y, g y (n y)) * φ ((x :: l).map fun x => siteEffect ε x (n x)).prod =
          (∏ y, g y (n y)) * φ (l.map fun x => siteEffect ε x (n x)).prod +
            ∑ a, (2 * ε x) * ((∏ y, g' a y (n y)) *
              φ' a (l.map fun x => siteEffect ε x (n x)).prod) := by
      intro n
      rw [List.map_cons, List.prod_cons, law_effect_real, add_mul, one_mul, map_add, mul_add,
        Finset.sum_mul, map_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc, map_smul, hprod, smul_eq_mul, hφ']
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      ring
    have hcont : ∀ (ψ : FockOp Λ →ₗ[ℝ] ℝ) (f : Λ → Sphere → ℝ), (∀ y, Continuous (f y)) →
        Continuous fun n : Λ → Sphere =>
          (∏ y, f y (n y)) * ψ (l.map fun x => siteEffect ε x (n x)).prod := fun ψ f hf =>
      (continuous_finsetProd _ fun y _ => (hf y).comp (continuous_apply y)).mul
        (law_list_continuous ε l ψ)
    have hmap : ∀ a, (l.map fun y => lawMean ε y (g' a y)) = l.map fun y => lawMean ε y (g y) := by
      intro a
      refine List.map_congr_left fun y hy => ?_
      have hyx : y ≠ x := by rintro rfl; exact hl.1 hy
      simp only [hg', Function.update_of_ne hyx]
    simp only [hsplit]
    rw [integral_add (law_integrable _ (hcont φ g hg))
        (integrable_finsetSum _ fun a _ => (law_integrable _ (hcont _ _ (hgc a))).const_mul _),
      integral_finsetSum _ fun a _ => (law_integrable _ (hcont _ _ (hgc a))).const_mul _,
      ih hl.2 φ g hg]
    simp only [integral_const_mul, ih hl.2 _ _ (hgc _), hmap]
    rw [hset, List.map_cons, List.prod_cons, lawMean, add_mul, map_add, Finset.sum_mul, map_sum,
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul, mul_add, ← Finset.mul_prod_erase _ _ hxl]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrest : ∏ y ∈ (Finset.univ \ l.toFinset).erase x, ∫ m, g' a y m ∂sphereProb =
          ∏ y ∈ (Finset.univ \ l.toFinset).erase x, ∫ m, g y m ∂sphereProb :=
        Finset.prod_congr rfl fun y hy => by
          simp only [hg', Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [← Finset.mul_prod_erase _ _ hxl, hrest]
      simp only [hg', Function.update_self, hφ', LinearMap.comp_apply, LinearMap.mulLeft_apply,
        smul_mul_assoc, map_smul, smul_eq_mul]
      ring

theorem law_mean_one (ε : Λ → ℝ) (x : Λ) : lawMean ε x (fun _ => 1) = 1 := by
  simp [lawMean, sphere_first_moment]

theorem law_mean_coord (ε : Λ → ℝ) (x : Λ) (a : Fin 3) :
    lawMean ε x (fun m => (m : Space) a) = (2 / 3 * ε x) • spinOp x a := by
  simp only [lawMean, sphere_first_moment, sphere_second_moment, zero_smul, zero_add]
  rw [Finset.sum_eq_single a (by intro b _ hb; simp [Ne.symm hb]) (by simp), ite_eq_left rfl]
  congr 1
  ring

theorem law_list_prod_pair {M ι : Type*} [Monoid M] [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    {x y : ι} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (f : ι → M)
    (h1 : ∀ z, z ≠ x → z ≠ y → f z = 1) (hc : Commute (f x) (f y)) :
    (l.map f).prod = f x * f y := by
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne hxy.symm).mpr hy
  have hperm : l.Perm (x :: y :: (l.erase x).erase y) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  have hcomm : ∀ z w, Commute (f z) (f w) := by
    intro z w
    by_cases hz : z = x ∨ z = y
    · by_cases hw : w = x ∨ w = y
      · rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact Commute.refl _ | exact hc | exact hc.symm
      · rw [not_or] at hw
        rw [h1 w hw.1 hw.2]
        exact Commute.one_right _
    · rw [not_or] at hz
      rw [h1 z hz.1 hz.2]
      exact Commute.one_left _
  rw [(hperm.map f).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall hcomm)),
    List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_eq_one, mul_one]
  intro A hA
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hA
  rw [(hl.erase x).mem_erase_iff, hl.mem_erase_iff] at hz
  exact h1 z hz.2.1 hz.1

/-- The real part of the Gibbs expectation, as a real linear functional. -/
noncomputable def lawFunctional (β : ℝ) (H : FockOp Λ) : FockOp Λ →ₗ[ℝ] ℝ where
  toFun A := (expect β H A).re
  map_add' A B := by rw [expect_add, Complex.add_re]
  map_smul' c A := by
    rw [← Complex.coe_smul, expect_smul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]

theorem law_functional_apply (β : ℝ) (H A : FockOp Λ) :
    lawFunctional β H A = (expect β H A).re := rfl

theorem law_density_continuous (ε : Λ → ℝ) (β : ℝ) (H : FockOp Λ) :
    Continuous fun n : Λ → Sphere => (expect β H (jointEffect ε n)).re :=
  law_list_continuous ε _ (lawFunctional β H)

theorem law_sdiff_toList :
    Finset.univ \ (Finset.univ : Finset Λ).toList.toFinset = ∅ := by
  simp

theorem law_total (ε : Λ → ℝ) (β : ℝ) {H : FockOp Λ} (hH : H.IsHermitian) :
    ∫ n, (expect β H (jointEffect ε n)).re ∂(Measure.pi fun _ : Λ => sphereProb) = 1 := by
  have h := law_integral_list ε _ (Finset.nodup_toList (Finset.univ : Finset Λ))
    (lawFunctional β H) (fun _ _ => 1) fun _ => continuous_const
  simp only [Finset.prod_const_one, one_mul, law_mean_one, law_functional_apply] at h
  rw [List.prod_eq_one (by simp), expect_one β hH, Complex.one_re, law_sdiff_toList,
    Finset.prod_empty, one_mul] at h
  exact h

theorem law_pair (ε : Λ → ℝ) (β : ℝ) (H : FockOp Λ) {x y : Λ} (hxy : x ≠ y) (a : Fin 3) :
    ∫ n : Λ → Sphere, (n x : Space) a * (n y : Space) a * (expect β H (jointEffect ε n)).re
        ∂(Measure.pi fun _ : Λ => sphereProb) =
      4 / 9 * (ε x * ε y * (expect β H (spinOp x a * spinOp y a)).re) := by
  set g : Λ → Sphere → ℝ := fun z m => if z = x ∨ z = y then (m : Space) a else 1 with hg
  have hgx : g x = fun m : Sphere => (m : Space) a := by funext m; simp [hg]
  have hgy : g y = fun m : Sphere => (m : Space) a := by funext m; simp [hg]
  have hgz : ∀ z, z ≠ x → z ≠ y → g z = fun _ => 1 := by
    intro z hzx hzy
    funext m
    simp [hg, hzx, hzy]
  have hgc : ∀ z, Continuous (g z) := by
    intro z
    by_cases hz : z = x ∨ z = y
    · simp only [hg, hz, ite_true]
      fun_prop
    · simp only [hg, hz, ite_false]
      fun_prop
  have hprod : ∀ n : Λ → Sphere, ∏ z, g z (n z) = (n x : Space) a * (n y : Space) a := by
    intro n
    rw [Fintype.prod_eq_mul x y hxy fun z hz => by rw [hgz z hz.1 hz.2], hgx, hgy]
  have h := law_integral_list ε _ (Finset.nodup_toList (Finset.univ : Finset Λ))
    (lawFunctional β H) g hgc
  rw [law_list_prod_pair _ (Finset.nodup_toList _) (by simp) (by simp) hxy
      (fun z => lawMean ε z (g z)) (fun z hzx hzy => by rw [hgz z hzx hzy, law_mean_one])
      (by
        rw [hgx, hgy, law_mean_coord, law_mean_coord]
        exact ((law_spin_commute hxy a a).smul_left _).smul_right _),
    hgx, hgy, law_mean_coord, law_mean_coord, law_sdiff_toList, Finset.prod_empty, one_mul,
    smul_mul_smul_comm, map_smul, smul_eq_mul] at h
  simp only [hprod, law_functional_apply] at h
  refine h.trans ?_
  ring

/-! ### The law of the measurement -/

/-- Section 2.3: the product measurement has a law that is a probability measure. -/
theorem sec_4_law_probability_proof (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ)
    (H : FockOp Λ) (hH : H.IsHermitian) : IsProbabilityMeasure (measurementLaw ε β H) := by
  refine ⟨?_⟩
  rw [measurementLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (law_integrable _ (law_density_continuous ε β H))
      (Filter.Eventually.of_forall fun n => law_density_nonneg ε hε β hH n),
    law_total ε β hH, ENNReal.ofReal_one]

theorem law_integral_eq (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ) {H : FockOp Λ}
    (hH : H.IsHermitian) (f : (Λ → Sphere) → ℝ) :
    ∫ n, f n ∂(measurementLaw ε β H) =
      ∫ n, f n * (expect β H (jointEffect ε n)).re ∂(Measure.pi fun _ : Λ => sphereProb) := by
  rw [measurementLaw, integral_withDensity_eq_integral_toReal_smul
    (law_density_continuous ε β H).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun n => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only [ENNReal.toReal_ofReal (law_density_nonneg ε hε β hH n), smul_eq_mul, mul_comm]

/-- The square of the average of the recorded vectors, with the diagonal terms evaluated. -/
theorem law_average_sq [Nonempty Λ] (n : Λ → Sphere) :
    ‖(Fintype.card Λ : ℝ)⁻¹ • ∑ x, recorded n x‖ ^ 2 =
      ((Fintype.card Λ : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y ∈ Finset.univ.erase x, ∑ a : Fin 3,
        9 / 4 * ((n x : Space) a * (n y : Space) a) + 9 / (4 * Fintype.card Λ) := by
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinner : ∀ x y, inner ℝ (recorded n x) (recorded n y) =
      ∑ a : Fin 3, 9 / 4 * ((n x : Space) a * (n y : Space) a) := by
    intro x y
    simp only [recorded, PiLp.inner_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hdiag : ∀ x, inner ℝ (recorded n x) (recorded n x) = 9 / 4 := by
    intro x
    rw [real_inner_self_eq_norm_sq, recorded, norm_smul, norm_eq_of_mem_sphere]
    norm_num
  have hsum : ‖∑ x, recorded n x‖ ^ 2 = ∑ x, ∑ y ∈ Finset.univ.erase x, ∑ a : Fin 3,
      9 / 4 * ((n x : Space) a * (n y : Space) a) + 9 / 4 * Fintype.card Λ := by
    have hrow : ∀ x, ∑ y, inner ℝ (recorded n x) (recorded n y) =
        ∑ y ∈ Finset.univ.erase x, ∑ a : Fin 3, 9 / 4 * ((n x : Space) a * (n y : Space) a)
          + 9 / 4 := by
      intro x
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x), hdiag]
      simp only [hinner]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, hrow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (9 / 4)]
  have hscalar : ∀ N S : ℝ, N ≠ 0 →
      N⁻¹ ^ 2 * (S + 9 / 4 * N) = (N ^ 2)⁻¹ * S + 9 / (4 * N) := by
    intro N S hN0
    field_simp
  rw [norm_smul, mul_pow, hsum, norm_inv, Real.norm_natCast, hscalar _ _ hN]

/-- Section 4, macroscopic order: for distinct sites the product measurement has the exact staggered
spin product moments, and every recorded vector has length `3/2`. -/
theorem sec_4_second_moment_proof [Nonempty Λ] (ε : Λ → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (β : ℝ)
    (H : FockOp Λ) (hH : H.IsHermitian) :
    ∫ n, ‖(Fintype.card Λ : ℝ)⁻¹ • ∑ x, recorded n x‖ ^ 2 ∂(measurementLaw ε β H) =
      ((Fintype.card Λ : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y ∈ Finset.univ.erase x,
        ε x * ε y * (expect β H (∑ a : Fin 3, spinOp x a * spinOp y a)).re
      + 9 / (4 * Fintype.card Λ) := by
  have : IsProbabilityMeasure (measurementLaw ε β H) := sec_4_law_probability_proof ε hε β H hH
  have hint : ∀ (x y : Λ) (a : Fin 3), Integrable
      (fun n : Λ → Sphere => 9 / 4 * ((n x : Space) a * (n y : Space) a))
      (measurementLaw ε β H) := fun x y a => law_integrable _ (by fun_prop)
  simp only [law_average_sq]
  rw [integral_add (Integrable.const_mul (integrable_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun a _ => hint x y a) _)
      (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul]
  congr 2
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun a _ => hint x y a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun a _ => hint x y a]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [integral_finsetSum _ fun a _ => hint x y a, expect_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, law_integral_eq ε hε β hH,
    law_pair ε β H (Finset.ne_of_mem_erase hy).symm]
  ring

end ThermalHubbard
