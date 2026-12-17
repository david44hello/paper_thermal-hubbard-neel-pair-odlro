-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import ThermalHubbard.Defs.Torus
public import ThermalHubbard.Proofs.Attractive

/-!
# The even torus is bipartite, and the limit of the numerical lower bound
-/

@[expose] public section

namespace ThermalHubbard

open Filter Topology

theorem torus_adj_symm {d L : ℕ} {x y : Torus d L} (h : Adj x y) : Adj y x := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

theorem torus_onBonds_symm {d L : ℕ} {τ : Torus d L → Torus d L → ℝ}
    (hτ : ∀ x y, τ x y = τ y x) (x y : Torus d L) : onBonds τ x y = onBonds τ y x := by
  by_cases h : Adj x y
  · simp [onBonds, h, torus_adj_symm h, hτ x y]
  · have h' : ¬Adj y x := fun hc => h (torus_adj_symm hc)
    simp [onBonds, h, h']

theorem torus_stagger_sign {d L : ℕ} (x : Torus d L) : stagger x = 1 ∨ stagger x = -1 :=
  neg_one_pow_eq_or ℝ _

theorem torus_neg_one_pow_val {L : ℕ} [NeZero L] (hL : Even L) (a : ZMod L) :
    (-1 : ℝ) ^ (a + 1).val = -(-1) ^ a.val := by
  have hmod : ∀ k : ℕ, (-1 : ℝ) ^ (k % L) = (-1) ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k L, pow_add, pow_mul, hL.neg_one_pow, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add, ZMod.val_one_eq_one_mod, hmod, pow_one]
  ring

theorem torus_stagger_step {d L : ℕ} [NeZero L] (hL : Even L) (x : Torus d L) (i : Fin d) :
    stagger (x + Pi.single i 1) = -stagger x := by
  simp only [stagger, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (-1 : ℝ) ^ (x j).val) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ ((x + Pi.single i 1 : Torus d L) j).val
      = ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ (x j).val := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [h1, Pi.add_apply, Pi.single_eq_same, torus_neg_one_pow_val hL]
  ring

theorem torus_bipartite {d L : ℕ} [NeZero L] (hL : Even L) {τ : Torus d L → Torus d L → ℝ}
    (hτ : ∀ x y, τ x y = τ y x) : AttrBipartite stagger (onBonds τ) where
  sign := torus_stagger_sign
  symm := torus_onBonds_symm hτ
  bipartite := by
    intro x y hxy
    have hadj : Adj x y := by
      by_contra h
      exact hxy (by simp [onBonds, h])
    have hsq : ∀ z : Torus d L, stagger z * stagger z = 1 := by
      intro z
      rcases torus_stagger_sign z with h | h <;> rw [h] <;> norm_num
    obtain ⟨i, rfl | rfl⟩ := hadj
    · rw [torus_stagger_step hL, mul_neg, hsq]
    · rw [torus_stagger_step hL, neg_mul, hsq]

theorem torus_card (d L : ℕ) [NeZero L] : Fintype.card (Torus d L) = L ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem sec_1_2_lower_bound_limit_proof (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (lowerBound d) atTop (𝓝 0.0036) := by
  have hκ : (0 : ℝ) < (d : ℝ) - 2.20 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog : Tendsto (fun L : ℕ => Nat.log 2 L) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2 ^ b)] with L hL
    exact Nat.le_log_of_pow_le (by norm_num) hL
  have hR : Tendsto (fun L : ℕ => ((2 : ℝ) ^ Nat.log 2 L) ^ ((d : ℝ) - 2.20)) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hlog)
  have hexp : Tendsto (fun L : ℕ => Real.exp (-((2 : ℝ) ^ Nat.log 2 L) ^ ((d : ℝ) - 2.20)))
      atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hR
  have hN : Tendsto (fun L : ℕ => 9 / (4 * (L : ℝ) ^ d)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds (Tendsto.const_mul_atTop (by norm_num) ?_)
    exact (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul ((0.06 : ℝ) ^ 2) |>.sub hN
  have hval : (0.06 : ℝ) ^ 2 * (1 - 0) - 0 = 0.0036 := by norm_num
  rw [hval] at h
  exact h

end ThermalHubbard
