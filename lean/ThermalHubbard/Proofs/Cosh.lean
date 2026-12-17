-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.GibbsBounds
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Double commutator and the symmetric conjugation formula -/

public noncomputable section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


namespace Tilt

omit [DecidableEq n] in
lemma trace_sandwich (A G X : Matrix n n ℂ) :
    (A * G * A * X).trace = (G * (A * X * A)).trace := by
  simp only [mul_assoc]
  rw [trace_mul_comm A]
  simp only [mul_assoc]

lemma trace_aga (A G : Matrix n n ℂ) :
    (A * G * A).trace = (G * A ^ 2).trace := by
  rw [trace_mul_cycle, ← sq, trace_mul_comm]

lemma cosh_alg (A B H : Matrix n n ℂ) (hab : A * B = 1) (hba : B * A = 1) :
    A * (H - (1 / 2 : ℂ) • (A * H * B + B * H * A)) * A =
      (-(1 / 2 : ℝ)) • ⁅A, ⁅A, H⁆⁆ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, real_action, mul_sub,
    Matrix.mul_smul, mul_add, sub_mul, Matrix.smul_mul, add_mul, ← mul_assoc A (B * H) A, ← mul_assoc A B H,
    hab, one_mul, mul_assoc A (A * H * B) A, mul_assoc (A * H) B A, hba, mul_one]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  module

end Tilt

open Tilt

set_option linter.unusedVariables false in
theorem lemma_2_1_cosh_proof [Nonempty n] (β : ℝ) (H K A : Matrix n n ℂ) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hA : A = NormedSpace.exp ((1 / 2 : ℂ) • K))
    (Z : ℝ) (hZ : Z = (gibbs β H * A ^ 2).trace.re) :
    -(1 / (2 * Z)) * (gibbs β H * ⁅A, ⁅A, H⁆⁆).trace.re =
      (((Z : ℂ)⁻¹ • (A * gibbs β H * A)) *
        (H - (1 / 2 : ℂ) • (A * H * NormedSpace.exp (-(1 / 2 : ℂ) • K)
          + NormedSpace.exp (-(1 / 2 : ℂ) • K) * H * A))).trace.re := by
  let B := NormedSpace.exp (-(1 / 2 : ℂ) • K)
  have hab : A * B = 1 := by
    rw [hA, show B = NormedSpace.exp (-((1 / 2 : ℂ) • K)) by unfold B; rw [neg_smul]]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl ((1 / 2 : ℂ) • K)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hba : B * A = 1 := mul_eq_one_comm.mp hab
  rw [← Complex.ofReal_inv, real_action, Matrix.smul_mul, trace_smul, trace_sandwich,
    cosh_alg A B H hab hba, Matrix.mul_smul, trace_smul]
  simp only [Complex.smul_re, smul_eq_mul]
  ring

end ThermalHubbard
