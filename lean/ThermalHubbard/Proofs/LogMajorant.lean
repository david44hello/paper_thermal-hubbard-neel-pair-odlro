-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.LogPath
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A quadratic majorant for the logarithm derivative in mixed coordinates -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {R G A : Matrix n n ℂ}

open Set

/-- A quadratic majorant with a free matrix parameter. -/
def quad (t : ℝ) (R G A Y : Matrix n n ℂ) :=
  (A * G * Aᴴ).trace.re - 2 * (A * G * Yᴴ).trace.re +
  (1 - t) * (Y * G * Yᴴ).trace.re + t * (R * Y * Yᴴ).trace.re

lemma mixed_bound (hR : R.PosDef) (hG : G.PosDef)
    (A Y : Matrix n n ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let U := hR.1.eigenvectorUnitary
    let V := hG.1.eigenvectorUnitary
    let r := hR.1.eigenvalues
    let g := hG.1.eigenvalues
    t * (∑ i, ∑ j, g j * Complex.normSq (entry U V A i j) * slope t (r i) (g j)) ≤
      quad t R G A Y := by
  intro U V r g
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      slope_bound (entry U V A i j) (entry U V Y i j) ht
        (hR.eigenvalues_pos i) (hG.eigenvalues_pos j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have c := mixed_sum U V A Y (fun _ => 1) g
  have x := square_sum U V A (fun _ => 1) g
  have y := square_sum U V Y (fun _ => 1) g
  have z := square_sum U V Y r (fun _ => 1)
  simp only [U, V, r, g, one_mul, mul_one, diagIn_one, basis_id] at c x y z
  dsimp only [U, V, r, g, quad]
  rw [← c, ← x, ← y, ← z]
  simpa only [Finset.mul_sum] using h

lemma diag_sum (U : unitary (Matrix n n ℂ)) (hG : G.PosDef) (f : n → ℝ) :
    (∑ i, ∑ j, f i * (hG.1.eigenvalues j *
      Complex.normSq (entry U hG.1.eigenvectorUnitary 1 i j))) =
        (diagIn U f * G).trace.re := by
  simpa only [basis_id, mul_assoc, mul_one, conjTranspose_one] using
    square_sum U hG.1.eigenvectorUnitary 1 f hG.1.eigenvalues

lemma quad_diag (hA : A.IsHermitian) (hG : G.PosDef) (y : n → ℝ) (t : ℝ) :
    let U := hA.eigenvectorUnitary
    let V := hG.1.eigenvectorUnitary
    let a := hA.eigenvalues
    let w := fun i j => hG.1.eigenvalues j * Complex.normSq (entry U V 1 i j)
    quad t (A * G * A) G A (diagIn U y) =
      ∑ i, ∑ j, (a i * a i * w i j - 2 * (y i * a i * w i j) +
        (1 - t) * (y i * y i * w i j) + t * (a i * y i * y i * a i * w i j)) := by
  intro U V a w
  have hw (f : n → ℝ) : (∑ i, ∑ j, f i * w i j) = (diagIn U f * G).trace.re :=
    diag_sum U hG f
  let Y := diagIn U y
  have hr : (A * G * A * Y * Y).trace = (A * Y * Y * A * G).trace := by
    rw [show A * G * A * Y * Y = (A * G) * (A * Y * Y) by simp only [mul_assoc],
      trace_mul_comm (A * G), mul_assoc (A * Y * Y) A G]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  have hf := hw (fun i => a i * a i)
  have hk := hw (fun i => y i * a i)
  have hl := hw (fun i => y i * y i)
  have hm := hw (fun i => a i * y i * y i * a i)
  simp only [diagIn_mul, show diagIn U a = A from basis_id hA] at hf hk hl hm
  rw [quad, hA.eq, diagIn_adj, trace_mul_cycle A G A, trace_mul_cycle A G (diagIn U y),
    trace_mul_cycle (diagIn U y) G (diagIn U y), hr]
  unfold Y
  rw [← hf, ← hk, ← hl, ← hm]
  simp only [Finset.mul_sum, two_mul, Finset.sum_add_distrib]

lemma slope_comparison (hR : R.PosDef) (hG : G.PosDef) (hA : A.PosDef) (h : R = A * G * A)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let U := hR.1.eigenvectorUnitary
    let V := hG.1.eigenvectorUnitary
    let W := hA.1.eigenvectorUnitary
    let r := hR.1.eigenvalues
    let g := hG.1.eigenvalues
    let a := hA.1.eigenvalues
    t * (∑ i, ∑ j, g j * Complex.normSq (entry U V A i j) * slope t (r i) (g j)) ≤
      t * ∑ i, ∑ j, a i * a i * (g j * Complex.normSq (entry W V 1 i j)) *
        slope t (a i * a i) 1 := by
  intro U V W r g a
  let y := fun i => a i / blend t (a i * a i) 1
  have ht' := Ioo_subset_Icc_self ht
  refine le_trans (mixed_bound hR hG A (diagIn W y) ht') (le_of_eq ?_)
  rw [h, quad_diag hA.1 hG]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (slope_eq (a i) (g j * Complex.normSq (entry W V 1 i j)) t ht' (hA.eigenvalues_pos i)).symm

end ThermalHubbard.Tilt
