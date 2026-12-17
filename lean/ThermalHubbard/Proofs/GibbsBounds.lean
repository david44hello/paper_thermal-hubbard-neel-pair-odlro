-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.SpectralTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gibbs logarithm and free energy -/

public noncomputable section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


namespace Tilt
variable {H G R : Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
lemma real_action (r : ℝ) (A : Matrix n n ℂ) : (r : ℂ) • A = r • A := by
  ext i j
  simp [Complex.real_smul]

lemma log_scale (hG : G.PosDef) {r : ℝ} (hr : 0 < r) :
    matLog ((r : ℂ) • G) = Real.log r • (1 : Matrix n n ℂ) + matLog G := by
  rw [real_action]
  simpa only [Algebra.algebraMap_eq_smul_one, matLog, CFC.log] using
    CFC.log_smul' G hr hG.isStrictlyPositive

lemma weight_pos (β : ℝ) (hH : H.IsHermitian) : (gibbsWeight β H).PosDef := by
  have h : IsSelfAdjoint (((-β : ℝ) : ℂ) • H) := by
    rw [real_action]
    exact (IsSelfAdjoint.all _).smul hH.isSelfAdjoint
  exact (Matrix.isStrictlyPositive_iff_posDef.mp
    ((Matrix.isUnit_exp (((-β : ℝ) : ℂ) • H)).isStrictlyPositive h.exp_nonneg))

lemma gibbs_comm (β : ℝ) (H : Matrix n n ℂ) : Commute H (gibbs β H) :=
  ((Commute.refl H).smul_right ((-β : ℝ) : ℂ)).exp_right.smul_right _

variable [Nonempty n]

lemma partition_pos (β : ℝ) (hH : H.IsHermitian) : 0 < partitionFn β H :=
  (weight_pos β hH).trace_pos

lemma gibbs_pos (β : ℝ) (hH : H.IsHermitian) : (gibbs β H).PosDef := by
  have hp := Complex.pos_iff.mp (partition_pos β hH)
  have hw : ((partitionFn β H).re : ℂ) = partitionFn β H :=
    Complex.ext rfl hp.2
  unfold gibbs
  rw [← hw, ← Complex.ofReal_inv, real_action]
  exact (weight_pos β hH).smul (inv_pos.mpr hp.1)

lemma gibbs_density (β : ℝ) (hH : H.IsHermitian) : IsDensity (gibbs β H) := by
  refine ⟨(gibbs_pos β hH).posSemidef, ?_⟩
  rw [gibbs, trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (partition_pos β hH).ne'

lemma gibbs_log (β : ℝ) (hH : H.IsHermitian) :
    matLog (gibbs β H) =
      (-Real.log (partitionFn β H).re) • (1 : Matrix n n ℂ) + (-β) • H := by
  have hp := Complex.pos_iff.mp (partition_pos β hH)
  have hw : ((partitionFn β H).re : ℂ) = partitionFn β H := Complex.ext rfl hp.2
  unfold gibbs
  rw [← hw, ← Complex.ofReal_inv, log_scale (weight_pos β hH) (inv_pos.mpr hp.1),
    Real.log_inv, hw, gibbsWeight, real_action]
  have h : IsSelfAdjoint ((-β) • H) :=
    (IsSelfAdjoint.all _).smul hH.isSelfAdjoint
  rw [show matLog (NormedSpace.exp ((-β) • H)) = (-β) • H from CFC.log_exp _ h]

lemma free_energy (β : ℝ) (hβ : 0 < β) (hH : H.IsHermitian) (hR : IsDensity R) :
    β⁻¹ * relEntropy R (gibbs β H) =
      (R * H).trace.re - β⁻¹ * entropy R + pressure β H := by
  rw [relEntropy, gibbs_log β hH, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul,
    trace_sub, trace_add, trace_smul, trace_smul, hR.trace_eq_one]
  simp only [entropy, pressure, Complex.sub_re, Complex.add_re, Complex.smul_re,
    Complex.one_re, smul_eq_mul]
  field_simp
  ring

end Tilt
open Tilt

theorem eq_3_proof [Nonempty n] (β : ℝ) (hβ : 0 < β) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hρ : IsDensity ρ) :
    β⁻¹ * relEntropy ρ (gibbs β H) =
      ((ρ * H).trace.re - β⁻¹ * entropy ρ)
        - ((gibbs β H * H).trace.re - β⁻¹ * entropy (gibbs β H)) := by
  have h := free_energy β hβ hH (gibbs_density β hH)
  rw [show relEntropy (gibbs β H) (gibbs β H) = 0 by simp [relEntropy]] at h
  rw [free_energy β hβ hH hρ]
  linarith

theorem eq_3_nonneg_proof [Nonempty n] (β : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hρ : IsDensity ρ) : 0 ≤ relEntropy ρ (gibbs β H) := by
  have h := klein hρ.posSemidef (gibbs_pos β hH)
  rw [hρ.trace_eq_one, (gibbs_density β hH).trace_eq_one, sub_self] at h
  rwa [relEntropy, trace_sub, Complex.sub_re]

theorem eq_4_proof [Nonempty n] (β : ℝ) (hβ : 0 < β) (H V ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hV : V.IsHermitian) (hρ : IsDensity ρ) :
    (ρ * V).trace.re ≤
      β⁻¹ * relEntropy ρ (gibbs β H) + pressure β (H - V) - pressure β H := by
  have h := mul_nonneg (inv_pos.mpr hβ).le
    (eq_3_nonneg_proof β (H - V) ρ (hH.sub hV) hρ)
  rw [free_energy β hβ (hH.sub hV) hρ, mul_sub, trace_sub, Complex.sub_re] at h
  rw [free_energy β hβ hH hρ]
  linarith

end ThermalHubbard
