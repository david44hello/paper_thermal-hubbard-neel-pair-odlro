-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.TiltIntegral
import Mathlib.Tactic.FunProp

/-! # The averaged Gibbs tilt inequality -/

public noncomputable section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


open MeasureTheory

namespace Tilt

/-- Integration cancels the mass correction in the comparison with a
common reference state. -/
lemma integrate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → Matrix n n ℂ} (hi : Integrable R μ) (X : Matrix n n ℂ)
    (k Z : ℝ) (hz : Z = (∫ ω, R ω ∂μ).trace.re)
    {b c : Ω → ℝ} (hb : Integrable b μ) (hc : Integrable c μ)
    (h : ∀ ω, (R ω * X).trace.re ≤ k * b ω + c ω + (Z - (R ω).trace.re)) :
    ((∫ ω, R ω ∂μ) * X).trace.re ≤ k * (∫ ω, b ω ∂μ) + ∫ ω, c ω ∂μ := by
  have h₁ : Integrable (fun ω => (R ω * X).trace.re) μ :=
    (Complex.reLm.comp ((traceLinearMap n ℝ ℂ).comp
      (LinearMap.mulRight ℝ X))).toContinuousLinearMap.integrable_comp hi
  have h₂ : Integrable (fun ω => (R ω).trace.re) μ :=
    (Complex.reLm.comp (traceLinearMap n ℝ ℂ)).toContinuousLinearMap.integrable_comp hi
  have hd : Integrable (fun ω => Z - (R ω).trace.re) μ := (integrable_const Z).sub h₂
  have hp : Integrable (fun ω => k * b ω + c ω) μ := (hb.const_mul k).add hc
  have hs : Integrable (fun ω => k * b ω + c ω + (Z - (R ω).trace.re)) μ := hp.add hd
  have hi' := integral_mono h₁ hs h
  rw [integral_trace_right hi, integral_add hp hd, integral_add (hb.const_mul k) hc,
    integral_const_mul, integral_sub (integrable_const Z) h₂, integral_trace_re hi, ← hz] at hi'
  simpa only [integral_const, probReal_univ, one_smul, sub_self, add_zero] using hi'

end Tilt
open Tilt

theorem lemma_2_1_average_proof [Nonempty n] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (β : ℝ) (hβ : 0 < β) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (A : Ω → Matrix n n ℂ) (hA : ∀ ω, (A ω).PosDef) (hmeas : ∀ i j, Measurable fun ω => A ω i j)
    (hbound : ∃ C : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C)
    (Z : ℝ) (hZ : Z = ∫ ω, (gibbs β H * A ω ^ 2).trace.re ∂μ)
    (ρ : Matrix n n ℂ)
    (hρ : ρ = (Z : ℂ)⁻¹ • Matrix.of fun i j => ∫ ω, (A ω * gibbs β H * A ω) i j ∂μ) :
    0 < Z ∧ IsDensity ρ ∧
    β⁻¹ * relEntropy ρ (gibbs β H) ≤
      -(1 / (2 * Z)) * ∫ ω, (gibbs β H * ⁅A ω, ⁅A ω, H⁆⁆).trace.re ∂μ
        + 1 / (β * Z) *
          ∫ ω, (gibbs β H * (A ω ^ 2 * matLog ((Z : ℂ)⁻¹ • A ω ^ 2))).trace.re ∂μ := by
  let G := gibbs β H
  let R := fun ω => A ω * G * A ω
  have hm := Measurable.of_eval_matrix A hmeas
  have hi : Integrable R μ :=
    integrable_compact hm hbound (fun X => X * G * X) (by fun_prop)
  have hp : (∫ ω, R ω ∂μ).PosDef :=
    integral_pos hi (fun ω => sandwich_pos (gibbs_pos β hH) (hA ω))
  have ht : Z = (∫ ω, R ω ∂μ).trace.re := by
    rw [← integral_trace_re hi]
    simpa only [R, G, trace_aga] using hZ
  have hz : 0 < Z := ht.symm ▸ (Complex.pos_iff.mp hp.trace_pos).1
  have he : ρ = (Z : ℂ)⁻¹ • ∫ ω, R ω ∂μ :=
    hρ.trans (congrArg ((Z : ℂ)⁻¹ • ·) (integral_entries hi))
  have hnorm := normalized hp ht hz
  rw [← he] at hnorm
  refine ⟨hz, ⟨hnorm.1.posSemidef, hnorm.2⟩, ?_⟩
  have hb : Integrable (fun ω => (G * ⁅A ω, ⁅A ω, H⁆⁆).trace.re) μ := by
    refine integrable_compact hm hbound (fun X => (G * ⁅X, ⁅X, H⁆⁆).trace.re) ?_
    simp only [Ring.lie_def]
    exact Complex.continuous_re.comp (Continuous.matrix_trace (by fun_prop))
  have hc := integrable_log (μ := μ) hm hbound hA G hz
  have hu := integrate_bound hi (matLog ρ - matLog G) (-(β / 2)) Z ht hb hc
    (fun ω => pointwise β hH (hA ω) hz hnorm.1 hnorm.2)
  rw [relEntropy, ← mul_sub]
  conv_lhs =>
    arg 2
    rw [he, unscale]
  rw [he] at hu
  exact finish_bound hβ hz hu

end ThermalHubbard
