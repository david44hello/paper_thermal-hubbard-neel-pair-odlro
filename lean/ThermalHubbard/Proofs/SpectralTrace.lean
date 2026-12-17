-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Defs.Gibbs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace in two eigenbases and Klein's inequality -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {R G A : Matrix n n ℂ}

/-- An operator diagonal in the given orthonormal basis. -/
def diagIn (U : unitary (Matrix n n ℂ)) (f : n → ℝ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (f i : ℂ))

/-- Coordinates in possibly different bases for the rows and columns. -/
def entry (U V : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :=
  star (U : Matrix n n ℂ) * X * (V : Matrix n n ℂ)

variable (U V : unitary (Matrix n n ℂ))

@[simp] lemma diagIn_one : diagIn U (fun _ => 1) = 1 := by
  simp [diagIn]

lemma diagIn_add (f g : n → ℝ) :
    diagIn U (fun i => f i + g i) = diagIn U f + diagIn U g := by
  simp only [diagIn, ← map_add, diagonal_add, Complex.ofReal_add]

lemma diagIn_mul (f g : n → ℝ) :
    diagIn U (fun i => f i * g i) = diagIn U f * diagIn U g := by
  simp only [diagIn, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul]

lemma diagIn_adj (f : n → ℝ) : (diagIn U f)ᴴ = diagIn U f := by
  rw [← star_eq_conjTranspose, diagIn, ← map_star, star_eq_conjTranspose,
    diagonal_conjTranspose]
  simp [Pi.star_def]

lemma basis_id (hR : R.IsHermitian) :
    diagIn hR.eigenvectorUnitary hR.eigenvalues = R :=
  hR.spectral_theorem.symm

lemma basis_log (hR : R.IsHermitian) :
    diagIn hR.eigenvectorUnitary (fun i => Real.log (hR.eigenvalues i)) = matLog R :=
  by
    rw [matLog, hR.cfc_eq, IsHermitian.cfc, diagIn, RCLike.ofReal_eq_complex_ofReal]
    rfl

/-- Bilinear spectral sum for a trace in mixed coordinates. -/
lemma mixed_sum (X Y : Matrix n n ℂ) (f g : n → ℝ) :
    (∑ i, ∑ j, f i * g j * ((entry U V X i j) * star (entry U V Y i j)).re) =
      (diagIn U f * X * diagIn V g * Yᴴ).trace.re := by
  let F := diagonal fun i => (f i : ℂ)
  let K := diagonal fun i => (g i : ℂ)
  have h : (diagIn U f * X * diagIn V g * Yᴴ).trace =
      (F * entry U V X * K * (entry U V Y)ᴴ).trace := by
    simp only [diagIn, Unitary.conjStarAlgAut_apply, entry, star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, F, K, mul_assoc]
    rw [trace_mul_comm (U : Matrix n n ℂ)]
    simp only [mul_assoc]
  rw [h, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma square_sum (X : Matrix n n ℂ) (f g : n → ℝ) :
    (∑ i, ∑ j, f i * g j * Complex.normSq (entry U V X i j)) =
      (diagIn U f * X * diagIn V g * Xᴴ).trace.re := by
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using
    mixed_sum U V X X f g

lemma klein_scalar (r g : ℝ) (hr : 0 ≤ r) (hg : 0 < g) :
    r - g ≤ r * Real.log r - r * Real.log g := by
  rcases hr.eq_or_lt with heq | hpos
  · subst r
    simp [hg.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hg hpos)
  rw [Real.log_div hg.ne' hpos.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hpos.le
  rw [mul_sub r _ 1, mul_div_cancel₀ _ hpos.ne'] at h'
  linarith

/-- Klein's inequality also for unnormalized states. The first argument
may be singular, with the convention `0 log 0 = 0`. -/
lemma klein (hR : R.PosSemidef) (hG : G.PosDef) :
    R.trace.re - G.trace.re ≤ (R * matLog R).trace.re - (R * matLog G).trace.re := by
  let U := hR.1.eigenvectorUnitary
  let V := hG.1.eigenvectorUnitary
  let r := hR.1.eigenvalues
  let g := hG.1.eigenvalues
  let w := fun i j => Complex.normSq (entry U V 1 i j)
  have h : (∑ i, ∑ j, (r i * 1 * w i j - 1 * g j * w i j)) ≤
      ∑ i, ∑ j, (r i * Real.log (r i) * 1 * w i j - r i * Real.log (g j) * w i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa only [mul_one, one_mul, sub_mul] using mul_le_mul_of_nonneg_right
      (klein_scalar (r i) (g j) (hR.eigenvalues_nonneg i) (hG.eigenvalues_pos j))
      (Complex.normSq_nonneg (entry U V 1 i j))
  simp only [w, Finset.sum_sub_distrib] at h
  rw [square_sum U V 1 r (fun _ => 1), square_sum U V 1 (fun _ => 1) g,
    square_sum U V 1 (fun i => r i * Real.log (r i)) (fun _ => 1),
    square_sum U V 1 r (fun j => Real.log (g j)), diagIn_mul] at h
  simpa only [U, V, r, g, diagIn_one, basis_id, basis_log,
    conjTranspose_one, mul_one, one_mul] using h

end ThermalHubbard.Tilt
