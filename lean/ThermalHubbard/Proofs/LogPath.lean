-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.SpectralTrace
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar comparison along a logarithmic path -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


open Set

def blend (t r g : ℝ) := (1 - t) * g + t * r

lemma blend_pos {t r g : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hg : 0 < g) :
    0 < blend t r g := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simpa [blend] using hg
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hg.le) (mul_pos h hr)

def slope (t r g : ℝ) := (r - g) / blend t r g

lemma deriv_log_blend {t r g : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hg : 0 < g) :
    HasDerivAt (fun u => Real.log (blend u r g)) (slope t r g) t := by
  have h : HasDerivAt (fun u => blend u r g) (r - g) t := by
    have h₁ := (((hasDerivAt_id' t).const_sub 1).mul_const g).add
      ((hasDerivAt_id' t).mul_const r)
    rw [show r - g = -1 * g + 1 * r by ring]
    exact h₁
  exact h.log (blend_pos ht hr hg).ne'

/-- Compare two finite weighted sums of log increments by comparing
their derivatives along the affine segments. -/
lemma log_path {α : Type*} [Fintype α]
    (p q r g a : α → ℝ) (hr : ∀ i, 0 < r i) (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 < a i)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      t * (∑ i, p i * slope t (r i) (g i)) ≤ t * ∑ i, q i * slope t (a i) 1) :
    (∑ i, p i * Real.log (r i)) - (∑ i, p i * Real.log (g i)) ≤
      ∑ i, q i * Real.log (a i) := by
  let F := fun t => (∑ i, p i * Real.log (blend t (r i) (g i))) -
    ∑ i, q i * Real.log (blend t (a i) 1)
  let D := fun t => (∑ i, p i * slope t (r i) (g i)) - ∑ i, q i * slope t (a i) 1
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (D t) t := by
    intro t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (deriv_log_blend ht (hr i) (hg i)).const_mul (p i)).sub
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (deriv_log_blend ht (ha i) zero_lt_one).const_mul (q i))
  have hm : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    exact sub_nonpos.mpr (le_of_mul_le_mul_left (h t ht) ht.1)
  have hl := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [F, blend] at hl
  linarith

/-- An entrywise completion of squares, sharp at `y = g x / blend t r g`. -/
lemma slope_bound (x y : ℂ) {t r g : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hg : 0 < g) :
    t * (g * Complex.normSq x * slope t r g) ≤
      g * Complex.normSq x - 2 * (g * (x * star y).re) +
      (1 - t) * (g * Complex.normSq y) + t * (r * Complex.normSq y) := by
  have hD := blend_pos ht hr hg
  rw [slope, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hD]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  have h₁ := sq_nonneg (g * x.re - blend t r g * y.re)
  have h₂ := sq_nonneg (g * x.im - blend t r g * y.im)
  unfold blend at *
  linarith only [h₁, h₂]

/-- The diagonal choice of the auxiliary operator attains the scalar bound. -/
lemma slope_eq (a w t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 < a) :
    let y := a / blend t (a * a) 1
    t * (a * a * w * slope t (a * a) 1) =
      a * a * w - 2 * (y * a * w) + (1 - t) * (y * y * w) + t * (a * y * y * a * w) := by
  have hD := blend_pos ht (mul_pos ha ha) zero_lt_one
  dsimp only [slope]
  set D := blend t (a * a) 1 with hD'
  have hr : D ≠ 0 := ne_of_gt hD
  field_simp
  rw [hD']
  unfold blend
  ring

end ThermalHubbard.Tilt
