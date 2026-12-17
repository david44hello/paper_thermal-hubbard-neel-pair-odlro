-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import ThermalHubbard.Defs.Torus

/-!
# The product measurement of the spins, and the estimate of Section 4

At every site, independently, one measures the spin in a uniformly random direction. The recorded
vector at the site `x` is `m_x = (3/2) n_x` with a unit vector `n_x`. The operator-valued density of
`n_x` is `(1 + 2 ε_x n_x · S_x) dσ(n_x)`, where `σ` is the uniform probability measure on the sphere.
-/

@[expose] public section

namespace ThermalHubbard

open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of three-dimensional space. -/
abbrev Sphere := Metric.sphere (0 : Space) 1

/-- The uniform probability measure on the unit sphere. -/
noncomputable def sphereProb : Measure Sphere :=
  ((volume : Measure Space).toSphere Set.univ)⁻¹ • (volume : Measure Space).toSphere

section

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The density `1 + 2 ε_x n · S_x` of the measurement at the site `x`. -/
noncomputable def siteEffect (ε : Λ → ℝ) (x : Λ) (n : Sphere) : FockOp Λ :=
  1 + ((2 * ε x : ℝ) : ℂ) • ∑ a : Fin 3, ((n : Space) a : ℂ) • spinOp x a

/-- The density of the product measurement: the product over all sites. The factors commute. -/
noncomputable def jointEffect (ε : Λ → ℝ) (n : Λ → Sphere) : FockOp Λ :=
  ((Finset.univ : Finset Λ).toList.map fun x => siteEffect ε x (n x)).prod

/-- The law of the directions `(n_x)` in the Gibbs state of the Hamiltonian `H`. -/
noncomputable def measurementLaw (ε : Λ → ℝ) (β : ℝ) (H : FockOp Λ) : Measure (Λ → Sphere) :=
  (Measure.pi fun _ : Λ => sphereProb).withDensity fun n =>
    ENNReal.ofReal (expect β H (jointEffect ε n)).re

end

/-- The recorded vector `m_x = (3/2) n_x`, of length `3/2`. -/
noncomputable def recorded {Λ : Type*} (n : Λ → Sphere) (x : Λ) : Space := (3 / 2 : ℝ) • (n x : Space)

/-- The average `u(y) = ∑ₓ w(x - y) m_x` of the recorded vectors, with the weights `w`. -/
noncomputable def smoothed {d L : ℕ} [NeZero L] (w : Torus d L → ℝ) (n : Torus d L → Sphere)
    (y : Torus d L) : Space := ∑ x, w (x - y) • recorded n x

/-- The event that all averages `u(y)` have length at least `.065`, and that their directions differ
by at most `.01`. -/
def AlignedEvent {d L : ℕ} [NeZero L] (w : Torus d L → ℝ) : Set (Torus d L → Sphere) :=
  {n | (∀ y, 0.065 ≤ ‖smoothed w n y‖) ∧
    ∀ y y', ‖‖smoothed w n y‖⁻¹ • smoothed w n y - ‖smoothed w n y'‖⁻¹ • smoothed w n y'‖ ≤ 0.01}

/-- **The estimate of Section 4 of the paper at the largest scale, for given constants.** This is a
definition of a statement. The statement is NOT proved in this library. Theorem 1.1 is derived from
it.

Let `R` be the largest power of two that is at most `L`, and `κ = d - 2.20`. The estimate says that,
in the symmetric Gibbs state and for all parameters in the range of Theorem 1.1, the averages of the
recorded vectors over boxes of size `R` are aligned, except with probability at most `exp(-R^κ)`. In
the paper the weights `w` are the normalized weights of a smooth kernel of width `R`. Here it is
enough that some probability weights have this property. -/
def AngularEstimate (d : ℕ) (εd cd U₀ : ℝ) (L₀ : ℕ) : Prop :=
  (0 < εd ∧ εd ≤ 1 / 20) ∧ (0 < cd ∧ cd ≤ 1 / 14) ∧
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → L₀ ≤ L →
      ∀ (t U T : ℝ) (τ : Torus d L → Torus d L → ℝ), 0 < t → 0 < U → NearUniform εd t τ →
        U₀ ≤ U / t → 0 < T → T ≤ cd * t ^ 2 / U →
          ∃ w : Torus d L → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
            measurementLaw stagger T⁻¹ (hubbard (onBonds τ) U) (AlignedEvent w)ᶜ ≤
              ENNReal.ofReal (Real.exp (-((2 : ℝ) ^ Nat.log 2 L) ^ ((d : ℝ) - 2.20)))

end ThermalHubbard
