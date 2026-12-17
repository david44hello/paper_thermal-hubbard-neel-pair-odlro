-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.LogComparison
public import ThermalHubbard.Proofs.Cosh
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Pointwise comparison with an arbitrary positive reference state -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


variable {H G A R ρ : Matrix n n ℂ} {Z : ℝ}

lemma comm_trace (h : Commute H G) (A : Matrix n n ℂ) :
    (G * ⁅A, ⁅A, H⁆⁆).trace.re =
      2 * ((A ^ 2 * G * H).trace.re - (A * G * A * H).trace.re) := by
  have e : ⁅A, ⁅A, H⁆⁆ = A ^ 2 * H - A * H * A - A * H * A + H * A ^ 2 := by
    simp only [Ring.lie_def]
    noncomm_ring
  have hx : (G * (A ^ 2 * H)).trace = (A ^ 2 * G * H).trace := by
    rw [← mul_assoc, trace_mul_cycle, h.eq, trace_mul_comm (G * H), mul_assoc]
  have hy : (G * (H * A ^ 2)).trace = (A ^ 2 * G * H).trace := by
    rw [← mul_assoc, trace_mul_cycle]
  rw [e, mul_add, mul_sub, mul_sub, trace_add, trace_sub, trace_sub, hx, hy,
    ← trace_sandwich]
  simp only [Complex.add_re, Complex.sub_re]
  ring

lemma trace_match (A G : Matrix n n ℂ) :
    (A ^ 2 * G).trace = (A * G * A).trace := by
  rw [trace_aga, trace_mul_comm]

lemma log_drift [Nonempty n] (β : ℝ) (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    let G := gibbs β H
    (A ^ 2 * G * matLog G).trace.re - (A * G * A * matLog G).trace.re =
      -(β / 2) * (G * ⁅A, ⁅A, H⁆⁆).trace.re := by
  dsimp only
  rw [gibbs_log β hH, comm_trace (gibbs_comm β H)]
  simp only [mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul, trace_match]
  ring

lemma log_rescale (hA : A.PosDef) (hZ : 0 < Z) (G : Matrix n n ℂ) :
    (G * (A ^ 2 * matLog ((Z : ℂ)⁻¹ • A ^ 2))).trace.re =
      (G * (A ^ 2 * matLog (A ^ 2))).trace.re - Real.log Z * (A * G * A).trace.re := by
  rw [← Complex.ofReal_inv, log_scale (square_pos hA) (inv_pos.mpr hZ), Real.log_inv, trace_aga]
  simp only [mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  ring

/-- The normalization is common to all samples. The excess mass term
`Z - Tr(A G A)` integrates to zero. -/
lemma pointwise [Nonempty n] (β : ℝ) (hH : H.IsHermitian) (hA : A.PosDef)
    (hZ : 0 < Z) (hρ : ρ.PosDef) (htr : ρ.trace = 1) :
    let G := gibbs β H
    ((A * G * A) * (matLog ρ - matLog G)).trace.re ≤
      -(β / 2) * (G * ⁅A, ⁅A, H⁆⁆).trace.re +
      (G * (A ^ 2 * matLog ((Z : ℂ)⁻¹ • A ^ 2))).trace.re +
      (Z - (A * G * A).trace.re) := by
  let G := gibbs β H
  let R := A * G * A
  have hG : G.PosDef := gibbs_pos β hH
  have hR : R.PosDef := sandwich_pos hG hA
  have hK : ((Z : ℂ) • ρ).PosDef := by rw [real_action]; exact hρ.smul hZ
  have hk := klein hR.posSemidef hK
  rw [log_scale hρ hZ, trace_smul, htr, smul_eq_mul, mul_one, Complex.ofReal_re, mul_add,
    Matrix.mul_smul, mul_one, trace_add, Complex.add_re, trace_smul, Complex.smul_re,
    smul_eq_mul] at hk
  have hs := sandwich_log hG hA hR rfl
  have hd := log_drift β hH A
  have hl := log_rescale hA hZ G
  dsimp only [R, G] at hk hs hd hl ⊢
  rw [mul_sub, trace_sub, Complex.sub_re]
  linarith only [hk, hs, hd, hl]

omit [DecidableEq n] in
lemma normalized (hR : R.PosDef) (hz : Z = R.trace.re) (hZ : 0 < Z) :
    ((Z : ℂ)⁻¹ • R).PosDef ∧ ((Z : ℂ)⁻¹ • R).trace = 1 := by
  have ht : (Z : ℂ) = R.trace := Complex.ext hz (Complex.nonneg_iff.mp hR.posSemidef.trace_nonneg).2
  constructor
  · rw [← Complex.ofReal_inv, real_action]
    exact hR.smul (inv_pos.mpr hZ)
  · rw [trace_smul, smul_eq_mul, ← ht]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne')

omit [DecidableEq n] in
lemma unscale (R X : Matrix n n ℂ) (Z : ℝ) :
    (((Z : ℂ)⁻¹ • R) * X).trace.re = Z⁻¹ * (R * X).trace.re := by
  rw [← Complex.ofReal_inv, real_action, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

lemma finish_bound {β a b c : ℝ} (hβ : 0 < β) (hZ : 0 < Z)
    (h : a ≤ -(β / 2) * b + c) :
    β⁻¹ * (Z⁻¹ * a) ≤ -(1 / (2 * Z)) * b + 1 / (β * Z) * c := by
  field_simp
  linarith

end ThermalHubbard.Tilt

namespace ThermalHubbard
open Matrix Tilt
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem lemma_2_1_proof [Nonempty n] (β : ℝ) (hβ : 0 < β) (H A : Matrix n n ℂ) (hH : H.IsHermitian)
    (hA : A.PosDef) (Z : ℝ) (hZ : Z = (gibbs β H * A ^ 2).trace.re) :
    0 < Z ∧ IsDensity ((Z : ℂ)⁻¹ • (A * gibbs β H * A)) ∧
    β⁻¹ * relEntropy ((Z : ℂ)⁻¹ • (A * gibbs β H * A)) (gibbs β H) ≤
      -(1 / (2 * Z)) * (gibbs β H * ⁅A, ⁅A, H⁆⁆).trace.re
        + 1 / (β * Z) * (gibbs β H * (A ^ 2 * matLog ((Z : ℂ)⁻¹ • A ^ 2))).trace.re := by
  let G := gibbs β H
  let R := A * G * A
  have hR : R.PosDef := sandwich_pos (gibbs_pos β hH) hA
  rw [← trace_aga] at hZ
  have hz : 0 < Z := hZ.symm ▸ (Complex.pos_iff.mp hR.trace_pos).1
  obtain ⟨hp, ht⟩ := normalized hR hZ hz
  refine ⟨hz, ⟨hp.posSemidef, ht⟩, ?_⟩
  have h := pointwise β hH hA hz hp ht
  dsimp only at h
  rw [← hZ, sub_self, add_zero] at h
  rw [relEntropy, ← mul_sub, unscale]
  exact finish_bound hβ hz h

end ThermalHubbard
