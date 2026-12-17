-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.Sandwich
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic.FunProp

/-! # Integrability of the tilt and positivity of the averaged density -/

public noncomputable section

namespace ThermalHubbard.Tilt

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]


open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A R : Ω → Matrix n n ℂ}

omit [DecidableEq n] in
lemma integrable_compact
    (hm : Measurable A) (hb : ∃ C : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (F : Matrix n n ℂ → E) (hc : Continuous F) :
    Integrable (fun ω => F (A ω)) μ := by
  obtain ⟨C, hC⟩ := hb
  let s := {f : n → n → ℂ | ∀ i j, f i j ∈ Metric.closedBall (0 : ℂ) C}
  have hs : IsCompact s := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ho : Continuous (Matrix.of : (n → n → ℂ) → Matrix n n ℂ) := continuous_id
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (hc.comp ho).continuousOn
  refine Integrable.of_bound (hc.measurable.comp hm).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => ?_)
  apply hM (A ω)
  intro i j
  simpa [Metric.mem_closedBall] using hC ω i j

/-- A continuous extension through matrices with a kernel. This is needed
because the family has no uniform positive lower bound. -/
def scaledLogTerm (Z : ℝ) (X : Matrix n n ℂ) :=
  Z • cfc (fun x : ℝ => x * Real.log x) (Z⁻¹ • (Xᴴ * X))

lemma cont_scaledLogTerm (Z : ℝ) :
    Continuous (scaledLogTerm (n := n) Z) := by
  have hc : Continuous fun X : Matrix n n ℂ => Z⁻¹ • (Xᴴ * X) :=
    by fun_prop
  have hh (X : Matrix n n ℂ) : IsSelfAdjoint (Z⁻¹ • (Xᴴ * X)) :=
    (IsSelfAdjoint.all _).smul (posSemidef_conjTranspose_mul_self X).1.isSelfAdjoint
  exact (continuous_const (y := Z)).smul (hc.cfc_of_mem_nhdsSet (fun x => x * Real.log x)
    Filter.univ_mem hh Real.continuous_mul_log.continuousOn)

lemma scaledLogTerm_eq {Z : ℝ} (hZ : 0 < Z) {X : Matrix n n ℂ} (hX : X.PosDef) :
    scaledLogTerm Z X = X ^ 2 * matLog ((Z : ℂ)⁻¹ • X ^ 2) := by
  have hY : IsSelfAdjoint (Z⁻¹ • (X ^ 2)) :=
    (IsSelfAdjoint.all _).smul (square_pos hX).1.isSelfAdjoint
  have hc : ContinuousOn Real.log (spectrum ℝ (Z⁻¹ • X ^ 2)) :=
    (Set.toFinite _).continuousOn _
  rw [scaledLogTerm, hX.1.eq, ← sq, cfc_mul (fun x : ℝ => x) Real.log _
      continuous_id.continuousOn hc, cfc_id' ℝ _ hY, Matrix.smul_mul,
    smul_smul, mul_inv_cancel₀ hZ.ne', one_smul, ← Complex.ofReal_inv, real_action, matLog]

lemma integrable_log (hm : Measurable A)
    (hb : ∃ C : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C) (ha : ∀ ω, (A ω).PosDef)
    (G : Matrix n n ℂ) {Z : ℝ} (hZ : 0 < Z) :
    Integrable (fun ω => (G * (A ω ^ 2 * matLog ((Z : ℂ)⁻¹ • A ω ^ 2))).trace.re) μ := by
  have h := integrable_compact (μ := μ) hm hb
    (fun X => (G * scaledLogTerm Z X).trace.re)
    (Complex.continuous_re.comp ((continuous_const (y := G)).mul (cont_scaledLogTerm Z)).matrix_trace)
  simpa only [fun ω => scaledLogTerm_eq hZ (ha ω)] using h

omit [IsProbabilityMeasure μ] in
lemma integral_entries (hi : Integrable R μ) :
    (Matrix.of fun i j => ∫ ω, R ω i j ∂μ) = ∫ ω, R ω ∂μ := by
  ext i j
  exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.integral_comp_comm hi

omit [IsProbabilityMeasure μ] in
lemma integral_trace_re (hi : Integrable R μ) :
    (∫ ω, (R ω).trace.re ∂μ) = (∫ ω, R ω ∂μ).trace.re :=
  (Complex.reLm.comp (traceLinearMap n ℝ ℂ)).toContinuousLinearMap.integral_comp_comm hi

omit [IsProbabilityMeasure μ] in
lemma integral_trace_right (hi : Integrable R μ) (X : Matrix n n ℂ) :
    (∫ ω, (R ω * X).trace.re ∂μ) = ((∫ ω, R ω ∂μ) * X).trace.re :=
  (Complex.reLm.comp ((traceLinearMap n ℝ ℂ).comp
    (LinearMap.mulRight ℝ X))).toContinuousLinearMap.integral_comp_comm hi

lemma integral_pos (hi : Integrable R μ) (hp : ∀ ω, (R ω).PosDef) :
    (∫ ω, R ω ∂μ).PosDef := by
  have hps : (∫ ω, R ω ∂μ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (integral_nonneg fun ω => (hp ω).posSemidef.nonneg)
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hps.1, ?_⟩
  intro v hv
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ := {
    toFun := fun X => (star v ⬝ᵥ X *ᵥ v).re
    map_add' := by intros; simp [add_mulVec, dotProduct_add]
    map_smul' := by intros; simp [smul_mulVec, dotProduct_smul] }
  refine Complex.pos_iff.mpr ⟨?_, (Complex.nonneg_iff.mp (hps.dotProduct_mulVec_nonneg v)).2⟩
  change 0 < L.toContinuousLinearMap (∫ ω, R ω ∂μ)
  rw [← L.toContinuousLinearMap.integral_comp_comm hi]
  have ht (ω : Ω) : 0 < L.toContinuousLinearMap (R ω) :=
    (Complex.pos_iff.mp ((hp ω).dotProduct_mulVec_pos hv)).1
  apply (integral_pos_iff_support_of_nonneg (fun ω => (ht ω).le)
    (L.toContinuousLinearMap.integrable_comp hi)).mpr
  have hs : Function.support (fun ω => L.toContinuousLinearMap (R ω)) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (ht ω).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

end ThermalHubbard.Tilt
