-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.GibbsBasic
public import ThermalHubbard.Proofs.Tilt

/-!
# The current bound from the pressure bound, by Gibbs duality
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem current_pressure_sub (β : ℝ) {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    pressure β K - pressure β H =
      β⁻¹ * Real.log ((partitionFn β K).re / (partitionFn β H).re) := by
  have h1 : 0 < (partitionFn β K).re := (Complex.lt_def.mp (partitionFn_pos β hK)).1
  have h2 : 0 < (partitionFn β H).re := (Complex.lt_def.mp (partitionFn_pos β hH)).1
  rw [pressure, pressure, Real.log_div h1.ne' h2.ne']
  ring

theorem thm_3_4_proof (β τ h M B : ℝ) (hβ : 0 < β) (hτ : 0 < τ) (hh : 0 < h) (H Q ρ : Matrix n n ℂ)
    (hH : H.IsHermitian) (hQ : Q.IsHermitian) (hρ : IsDensity ρ)
    (h33 : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Real.log ((partitionFn β (H - ((s * h / τ : ℝ) : ℂ) • Q)).re / (partitionFn β H).re) ≤
        β / τ * (M * B)) :
    h * |(ρ * Q).trace.re| ≤ τ * (β⁻¹ * relEntropy ρ (gibbs β H)) + M * B := by
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (h * (ρ * Q).trace.re) ≤ τ * (β⁻¹ * relEntropy ρ (gibbs β H)) + M * B := by
    intro s hs
    have hV : (((s * h / τ : ℝ) : ℂ) • Q).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hQ.eq]
      simp
    have h4 := eq_4_proof β hβ H (((s * h / τ : ℝ) : ℂ) • Q) ρ hH hV hρ
    rw [add_sub_assoc, current_pressure_sub β hH (hH.sub hV), Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at h4
    have hb : β⁻¹ * Real.log ((partitionFn β (H - ((s * h / τ : ℝ) : ℂ) • Q)).re
        / (partitionFn β H).re) ≤ M * B / τ := by
      calc _ ≤ β⁻¹ * (β / τ * (M * B)) := mul_le_mul_of_nonneg_left (h33 s hs) (inv_pos.mpr hβ).le
        _ = M * B / τ := by field_simp
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right hb _)) hτ.le
    calc s * (h * (ρ * Q).trace.re) = τ * (s * h / τ * (ρ * Q).trace.re) := by field_simp
      _ ≤ τ * (β⁻¹ * relEntropy ρ (gibbs β H) + M * B / τ) := h5
      _ = τ * (β⁻¹ * relEntropy ρ (gibbs β H)) + M * B := by field_simp
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rcases abs_cases (ρ * Q).trace.re with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] <;> linarith

end ThermalHubbard
