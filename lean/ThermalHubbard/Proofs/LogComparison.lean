-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.LogMajorant
public import ThermalHubbard.Proofs.GibbsBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Entropy of a positive sandwich -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {R G A : Matrix n n ℂ}

lemma log_sq_diag (hA : A.PosDef) :
    diagIn hA.1.eigenvectorUnitary (fun i => Real.log (hA.1.eigenvalues i * hA.1.eigenvalues i)) =
      matLog (A ^ 2) := by
  simp_rw [Real.log_mul (hA.eigenvalues_pos _).ne' (hA.eigenvalues_pos _).ne']
  rw [diagIn_add, basis_log]
  change CFC.log A + CFC.log A = CFC.log (A ^ 2)
  rw [CFC.log_pow' 2 A hA.isStrictlyPositive, two_smul]

lemma sandwich_pos (hG : G.PosDef) (hA : A.PosDef) : (A * G * A).PosDef := by
  simpa only [hA.1.isSelfAdjoint.star_eq] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hA.isUnit).mpr hG

lemma square_pos (hA : A.PosDef) : (A ^ 2).PosDef := by
  simpa only [sq, mul_one] using sandwich_pos Matrix.PosDef.one hA


omit [DecidableEq n] in
lemma path_sums (a g r : n → ℝ) (u v : n → n → ℝ)
    (ha : ∀ i, 0 < a i) (hg : ∀ i, 0 < g i) (hr : ∀ i, 0 < r i)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t * (∑ i, ∑ j, g j * u i j * slope t (r i) (g j)) ≤
      t * ∑ i, ∑ j, a i * a i * (g j * v i j) * slope t (a i * a i) 1) :
    (∑ i, ∑ j, Real.log (r i) * g j * u i j) -
    (∑ i, ∑ j, 1 * (g j * Real.log (g j)) * u i j) ≤
    ∑ i, ∑ j, a i * a i * Real.log (a i * a i) * (g j * v i j) := by
  have h := log_path (α := n × n)
    (fun ij => g ij.2 * u ij.1 ij.2) (fun ij => a ij.1 * a ij.1 * (g ij.2 * v ij.1 ij.2))
    (fun ij => r ij.1) (fun ij => g ij.2) (fun ij => a ij.1 * a ij.1)
    (fun ij => hr ij.1) (fun ij => hg ij.2)
    (fun ij => mul_pos (ha ij.1) (ha ij.1)) (by
      intro t ht
      simpa only [Fintype.sum_prod_type] using hd t ht)
  simpa only [Fintype.sum_prod_type, one_mul, mul_assoc, mul_left_comm, mul_comm] using h

lemma log_first (hR : R.IsHermitian) (hG : G.IsHermitian) (hA : A.IsHermitian)
    (h : R = A * G * A) :
    (∑ i, ∑ j, Real.log (hR.eigenvalues i) * hG.eigenvalues j *
      Complex.normSq (entry hR.eigenvectorUnitary hG.eigenvectorUnitary A i j)) =
    (R * matLog R).trace.re := by
  rw [square_sum hR.eigenvectorUnitary hG.eigenvectorUnitary A
    (fun i => Real.log (hR.eigenvalues i)) hG.eigenvalues,
    basis_log hR, basis_id hG, hA.eq,
    mul_assoc (matLog R) A G, mul_assoc, trace_mul_comm, ← h]

lemma log_second (hR : R.IsHermitian) (hG : G.IsHermitian) (hA : A.IsHermitian) :
    (∑ i, ∑ j, 1 * (hG.eigenvalues j * Real.log (hG.eigenvalues j)) *
      Complex.normSq (entry hR.eigenvectorUnitary hG.eigenvectorUnitary A i j)) =
    (A ^ 2 * G * matLog G).trace.re := by
  rw [square_sum hR.eigenvectorUnitary hG.eigenvectorUnitary A (fun _ => 1)
      (fun j => hG.eigenvalues j * Real.log (hG.eigenvalues j)),
    diagIn_one, one_mul, diagIn_mul, basis_id hG, basis_log hG, hA.eq,
    trace_mul_cycle, sq]
  simp only [mul_assoc]

lemma log_third (hA : A.PosDef) (hG : G.PosDef) :
    (∑ i, ∑ j, hA.1.eigenvalues i * hA.1.eigenvalues i *
      Real.log (hA.1.eigenvalues i * hA.1.eigenvalues i) *
      (hG.1.eigenvalues j * Complex.normSq (entry hA.1.eigenvectorUnitary
        hG.1.eigenvectorUnitary 1 i j))) =
    (G * (A ^ 2 * matLog (A ^ 2))).trace.re := by
  let a := hA.1.eigenvalues
  rw [diag_sum hA.1.eigenvectorUnitary hG (fun i => a i * a i * Real.log (a i * a i)),
    diagIn_mul, diagIn_mul, basis_id hA.1, log_sq_diag hA, ← sq, trace_mul_comm]

/-- The desired logarithmic inequality for a sandwich. We integrate the
entrywise quadratic comparison by comparing derivatives on the unit interval.
Only scalar logarithms are differentiated. No matrix commutation is assumed. -/
lemma sandwich_log (hG : G.PosDef) (hA : A.PosDef) (hR : R.PosDef) (h : R = A * G * A) :
    (R * matLog R).trace.re - (A ^ 2 * G * matLog G).trace.re ≤
      (G * (A ^ 2 * matLog (A ^ 2))).trace.re := by
  rw [← log_first hR.1 hG.1 hA.1 h, ← log_second hR.1 hG.1 hA.1, ← log_third hA hG]
  exact path_sums hA.1.eigenvalues hG.1.eigenvalues hR.1.eigenvalues
    (fun i j => Complex.normSq (entry hR.1.eigenvectorUnitary hG.1.eigenvectorUnitary A i j))
    (fun i j => Complex.normSq (entry hA.1.eigenvectorUnitary hG.1.eigenvectorUnitary 1 i j))
    hA.eigenvalues_pos hG.eigenvalues_pos hR.eigenvalues_pos
    (fun _ ht => slope_comparison hR hG hA h ht)

end ThermalHubbard.Tilt
