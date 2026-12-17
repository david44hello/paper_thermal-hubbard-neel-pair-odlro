-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import ThermalHubbard.Defs.Spin

/-!
# The even torus, the hypotheses on the hoppings, and the statement of Theorem 1.1
-/

@[expose] public section

namespace ThermalHubbard

open scoped ComplexOrder

/-- The box `(ℤ/Lℤ)^d`. -/
abbrev Torus (d L : ℕ) := Fin d → ZMod L

/-- Nearest neighbours on the torus: `x` and `y` differ by one step in one coordinate. -/
def Adj {d L : ℕ} (x y : Torus d L) : Prop :=
  ∃ i : Fin d, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1

/-- The staggering sign `ε_x = (-1)^(x₁ + ⋯ + x_d)`. -/
def stagger {d L : ℕ} (x : Torus d L) : ℝ := (-1) ^ ∑ i, (x i).val

open Classical in
/-- The bond strengths `t`, kept on nearest-neighbour bonds and set to `0` on all other pairs. -/
noncomputable def onBonds {d L : ℕ} (t : Torus d L → Torus d L → ℝ) : Torus d L → Torus d L → ℝ :=
  fun x y => if Adj x y then t x y else 0

/-- The strengths are symmetric, and on every bond they lie in `[(1 - ε) t₀, (1 + ε) t₀]`. -/
def NearUniform {d L : ℕ} (ε t₀ : ℝ) (t : Torus d L → Torus d L → ℝ) : Prop :=
  (∀ x y, t x y = t y x) ∧ ∀ x y, Adj x y → (1 - ε) * t₀ ≤ t x y ∧ t x y ≤ (1 + ε) * t₀

/-- The lower bound `b_L = (.06)² (1 - exp(-R^κ)) - 9 / (4 L^d)`, where `R` is the largest power of
two that is at most `L`, and `κ = d - 2.20`. -/
noncomputable def lowerBound (d L : ℕ) : ℝ :=
  (0.06 : ℝ) ^ 2 * (1 - Real.exp (-((2 : ℝ) ^ Nat.log 2 L) ^ ((d : ℝ) - 2.20)))
    - 9 / (4 * (L : ℝ) ^ d)

/-- **The statement of Theorem 1.1 of the paper (thermal Néel order), for given constants.** This
is a definition of a statement. The theorem `thm_1_1` derives it from the estimate `AngularEstimate`,
which is NOT proved in this library. Other theorems that need it take it as an explicit hypothesis. -/
def ThermalNeelOrder (d : ℕ) (εd cd U₀ : ℝ) (L₀ : ℕ) : Prop :=
  (0 < εd ∧ εd ≤ 1 / 20) ∧ (0 < cd ∧ cd ≤ 1 / 14) ∧
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → L₀ ≤ L →
      ∀ (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 < t → 0 < U → NearUniform εd t τ →
        U₀ ≤ U / t → 0 < T → T ≤ cd * t ^ 2 / U →
          (lowerBound d L : ℂ) ≤ orderQ stagger (onBonds τ) U T

end ThermalHubbard
