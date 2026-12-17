-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gibbs states, pressure and relative entropy of finite matrices

Operators on a finite-dimensional space with orthonormal basis `n` are matrices `Matrix n n ℂ`.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Gibbs weight `exp(-β H)`. -/
noncomputable def gibbsWeight (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (((-β : ℝ) : ℂ) • H)

/-- The partition function `Tr exp(-β H)`. -/
noncomputable def partitionFn (β : ℝ) (H : Matrix n n ℂ) : ℂ :=
  (gibbsWeight β H).trace

/-- The Gibbs state `exp(-β H) / Tr exp(-β H)`. -/
noncomputable def gibbs (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (partitionFn β H)⁻¹ • gibbsWeight β H

/-- The Gibbs expectation `Tr(γ A)`, where `γ` is the Gibbs state of `H`. -/
noncomputable def expect (β : ℝ) (H A : Matrix n n ℂ) : ℂ :=
  (gibbs β H * A).trace

/-- The pressure `β⁻¹ log Tr exp(-β K)`. -/
noncomputable def pressure (β : ℝ) (K : Matrix n n ℂ) : ℝ :=
  β⁻¹ * Real.log (partitionFn β K).re

/-- A density matrix: positive semidefinite with trace one. -/
structure IsDensity (ρ : Matrix n n ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1

/-- The logarithm of a Hermitian matrix, by the functional calculus (`Real.log 0 = 0`). -/
noncomputable def matLog (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.log A

/-- The von Neumann entropy `S(ρ) = -Tr(ρ log ρ)`. -/
noncomputable def entropy (ρ : Matrix n n ℂ) : ℝ :=
  -(ρ * matLog ρ).trace.re

/-- The relative entropy `D(ρ‖γ) = Tr(ρ log ρ - ρ log γ)`. It is used only for positive
definite `γ`. -/
noncomputable def relEntropy (ρ γ : Matrix n n ℂ) : ℝ :=
  (ρ * matLog ρ - ρ * matLog γ).trace.re

end ThermalHubbard
