-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Defs.Fock

/-!
# The spin-1/2 Heisenberg antiferromagnet

The space `(ℂ²)^{⊗Λ}` has the orthonormal basis of all spin configurations `Λ → Fin 2`, where `0` is
up and `1` is down.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

/-- Operators on `(ℂ²)^{⊗Λ}`. -/
abbrev SpinSpaceOp (Λ : Type*) := Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The spin-1/2 operator `S_x^a`: the matrix `½ σ^a` on the factor `x`, the identity on the other
factors. -/
noncomputable def siteSpin (x : Λ) (a : Fin 3) : SpinSpaceOp Λ := fun s s' =>
  if ∀ y, y ≠ x → s y = s' y then (1 / 2 : ℂ) * pauli a (s x) (s' x) else 0

/-- The Heisenberg Hamiltonian `∑ J_{xy} S_x · S_y`, where the sum is over the bonds, each counted
once. For a symmetric `J` it is half of the sum over ordered pairs. -/
noncomputable def heisenberg (J : Λ → Λ → ℝ) : SpinSpaceOp Λ :=
  (1 / 2 : ℂ) • ∑ x : Λ, ∑ y : Λ, (J x y : ℂ) • ∑ a : Fin 3, siteSpin x a * siteSpin y a

/-- The Gibbs expectation of `N⁻² |∑ₓ ε_x S_x|²` at temperature `T`, where the square is the sum of
the squares of the three components. -/
noncomputable def heisenbergOrder (ε : Λ → ℝ) (J : Λ → Λ → ℝ) (T : ℝ) : ℂ :=
  expect T⁻¹ (heisenberg J)
    (((Fintype.card Λ : ℂ) ^ 2)⁻¹ • ∑ a : Fin 3, (∑ x : Λ, (ε x : ℂ) • siteSpin x a) ^ 2)

end ThermalHubbard
