-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Proofs.TorusFacts

/-!
# The results on the even torus, and the pair and charge order given Theorem 1.1
-/

@[expose] public section

namespace ThermalHubbard

open Matrix Filter Topology
open scoped ComplexOrder

section

variable {d L : ℕ} [NeZero L]

theorem sec_1_1_half_filling_proof (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (u T : ℝ) (_hT : 0 < T) (x : Torus d L) :
    expect T⁻¹ (hubbard (onBonds τ) u) (siteNum x) = 1 :=
  attr_half_filling (torus_bipartite hL hτ) u T⁻¹ x

theorem sec_1_1_order_real_proof (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) :
    (orderQ stagger (onBonds τ) U T).im = 0 :=
  attr_orderQ_real stagger (torus_onBonds_symm hτ) U T

theorem sec_5_shiba_proof (hL : Even L) :
    ∃ W : FockOp (Torus d L), W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      (∀ x, W * ann (x, 0) * Wᴴ = ann (x, 0)) ∧
      (∀ x, W * ann (x, 1) * Wᴴ = (stagger x : ℂ) • cre (x, 1)) ∧
      ∀ (τ : Torus d L → Torus d L → ℝ), (∀ x y, τ x y = τ y x) → ∀ U : ℝ,
        W * hubbard (onBonds τ) U * Wᴴ =
          hubbard (onBonds τ) (-U) + ((U / 2 * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
  obtain ⟨W, hW, hW', h0, h1⟩ := attr_shiba (Λ := Torus d L) torus_stagger_sign
  refine ⟨W, hW, hW', h0, h1, fun τ hτ U => ?_⟩
  rw [attr_hubbard_conj (torus_bipartite hL hτ) hW hW' h0 h1 U, torus_card]
  push_cast
  rfl

theorem thm_1_2_identity_proof (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (_hT : 0 < T) :
    orderP (onBonds τ) U T = 2 * orderQ stagger (onBonds τ) U T / 3 :=
  attr_pair (torus_bipartite hL hτ) U T

theorem thm_1_2_eigenvalue_proof (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (_hT : 0 < T) :
    ∃ hM : (pairCorr (onBonds τ) (-U) T).IsHermitian, ∃ i,
      2 * (L : ℝ) ^ d * (orderQ stagger (onBonds τ) U T).re / 3 ≤ hM.eigenvalues i := by
  have h := attr_eigenvalue (torus_bipartite hL hτ) U T
  rw [torus_card] at h
  push_cast at h
  exact h

theorem thm_1_3_identity_proof (hL : Even L) (τ : Torus d L → Torus d L → ℝ)
    (hτ : ∀ x y, τ x y = τ y x) (U T : ℝ) (_hT : 0 < T) :
    orderC stagger (onBonds τ) U T = 4 * orderQ stagger (onBonds τ) U T / 3 :=
  attr_charge (torus_bipartite hL hτ) U T

theorem thm_1_2_proof {εd cd U₀ : ℝ} {L₀ : ℕ} (h11 : ThermalNeelOrder d εd cd U₀ L₀)
    (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L) (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ)
    (ht : 0 < t) (hU : 0 < U) (hτ : NearUniform εd t τ) (hUt : U₀ ≤ U / t)
    (hT : 0 < T) (hT' : T ≤ cd * t ^ 2 / U) :
    ∃ hM : (pairCorr (onBonds τ) (-U) T).IsHermitian, ∃ i,
      2 * (L : ℝ) ^ d * lowerBound d L / 3 ≤ hM.eigenvalues i := by
  obtain ⟨hM, i, hi⟩ := thm_1_2_eigenvalue_proof hL τ hτ.1 U T hT
  have hq := (Complex.le_def.mp (h11.2.2 L hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT')).1
  rw [Complex.ofReal_re] at hq
  refine ⟨hM, i, le_trans ?_ hi⟩
  gcongr

theorem thm_1_3_proof {εd cd U₀ : ℝ} {L₀ : ℕ} (h11 : ThermalNeelOrder d εd cd U₀ L₀)
    (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L) (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ)
    (ht : 0 < t) (hU : 0 < U) (hτ : NearUniform εd t τ) (hUt : U₀ ≤ U / t)
    (hT : 0 < T) (hT' : T ≤ cd * t ^ 2 / U) :
    ((4 * lowerBound d L / 3 : ℝ) : ℂ) ≤ orderC stagger (onBonds τ) U T := by
  have hq := h11.2.2 L hL hL4 hL₀ t U T τ ht hU hτ hUt hT hT'
  rw [thm_1_3_identity_proof hL τ hτ.1 U T hT]
  have h43 : (0 : ℂ) ≤ ((4 / 3 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have h := mul_le_mul_of_nonneg_left hq h43
  convert h using 1 <;> push_cast <;> ring

end

theorem thm_1_1_lower_limit_proof {d : ℕ} (hd : 3 ≤ d) {εd cd U₀ : ℝ} {L₀ : ℕ}
    (h11 : ThermalNeelOrder d εd cd U₀ L₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L →
      ∀ (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 < t → 0 < U → NearUniform εd t τ →
        U₀ ≤ U / t → 0 < T → T ≤ cd * t ^ 2 / U →
          0.0036 - δ ≤ (orderQ stagger (onBonds τ) U T).re := by
  have hlim := (sec_1_2_lower_bound_limit_proof d hd).eventually
    (lt_mem_nhds (show (0.0036 : ℝ) - δ < 0.0036 by linarith))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hlim
  refine ⟨max L₁ (max 4 L₀), fun L _ hL hLL t U T τ ht hU hτ hUt hT hT' => ?_⟩
  have h1 : L₁ ≤ L := le_trans (le_max_left _ _) hLL
  have h2 : 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL
  have h3 : L₀ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL
  have hq := (Complex.le_def.mp (h11.2.2 L hL h2 h3 t U T τ ht hU hτ hUt hT hT')).1
  rw [Complex.ofReal_re] at hq
  exact (hL₁ L h1).le.trans hq

end ThermalHubbard
