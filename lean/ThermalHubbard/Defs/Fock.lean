-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import ThermalHubbard.Defs.Gibbs

/-!
# The fermionic Fock space of a finite lattice and the Hubbard model

The modes are pairs `(x, σ)` of a site `x` and a spin `σ`, where `0` is up and `1` is down. The Fock
space has the orthonormal basis of all finite sets of modes (the occupied modes). The operators are
matrices in this basis, with the Jordan-Wigner signs.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

/-- A mode is a site with a spin: `0` is spin up, `1` is spin down. -/
abbrev Mode (Λ : Type*) := Λ × Fin 2

/-- Operators on the fermionic Fock space over the sites `Λ`. -/
abbrev FockOp (Λ : Type*) := Matrix (Finset (Mode Λ)) (Finset (Mode Λ)) ℂ

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The position of a mode in a fixed order of all modes. The two modes of a site are adjacent. -/
noncomputable def modeRank (m : Mode Λ) : ℕ :=
  2 * (Fintype.equivFin Λ m.1 : ℕ) + (m.2 : ℕ)

/-- The Jordan-Wigner sign: `-1` to the number of occupied modes before `m`. -/
noncomputable def jwSign (m : Mode Λ) (S : Finset (Mode Λ)) : ℂ :=
  (-1) ^ (S.filter fun k => modeRank k < modeRank m).card

/-- The annihilation operator `c_m`. It sends the basis vector of `S` to the signed basis vector of
`S.erase m` if `m` is occupied, and to `0` otherwise. -/
noncomputable def ann (m : Mode Λ) : FockOp Λ := fun S' S =>
  if m ∈ S ∧ S' = S.erase m then jwSign m S else 0

/-- The creation operator `c_m†`, the adjoint of `c_m`. -/
noncomputable def cre (m : Mode Λ) : FockOp Λ := (ann m)ᴴ

/-- The number operator `n_{xσ} = c_{xσ}† c_{xσ}`. -/
noncomputable def modeNum (m : Mode Λ) : FockOp Λ := cre m * ann m

/-- The number operator of a site, `n_x = n_{x↑} + n_{x↓}`. -/
noncomputable def siteNum (x : Λ) : FockOp Λ := modeNum (x, 0) + modeNum (x, 1)

/-- The charge defect `d_x = (n_x - 1)²`. -/
noncomputable def defect (x : Λ) : FockOp Λ := (siteNum x - 1) ^ 2

/-- The interaction `D = ½ ∑ₓ d_x`. -/
noncomputable def defectSum : FockOp Λ := (1 / 2 : ℂ) • ∑ x : Λ, defect x

/-- The hopping term `-∑ t_{xy} (c_{xσ}† c_{yσ} + c_{yσ}† c_{xσ})`, where the sum is over the bonds,
each counted once, and over the spins. For a symmetric `τ` it is the sum below over ordered pairs.
In the notation of the paper it is `t T`. -/
noncomputable def hoppingTerm (τ : Λ → Λ → ℝ) : FockOp Λ :=
  -∑ x : Λ, ∑ y : Λ, ∑ σ : Fin 2, (τ x y : ℂ) • (cre (x, σ) * ann (y, σ))

/-- The Hubbard Hamiltonian `H_c(u) = t T + u D` with hopping strengths `τ`. It is repulsive for
`u > 0` and attractive for `u < 0`. -/
noncomputable def hubbard (τ : Λ → Λ → ℝ) (u : ℝ) : FockOp Λ :=
  hoppingTerm τ + (u : ℂ) • defectSum

/-- The three Pauli matrices. -/
noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The spin operator `S_x^a = ½ ∑ c_{xσ}† (σ^a)_{σσ'} c_{xσ'}`. -/
noncomputable def spinOp (x : Λ) (a : Fin 3) : FockOp Λ :=
  (1 / 2 : ℂ) • ∑ σ : Fin 2, ∑ σ' : Fin 2, pauli a σ σ' • (cre (x, σ) * ann (x, σ'))

/-- The on-site pair operator `Δ_x = c_{x↓} c_{x↑}`. -/
noncomputable def pairOp (x : Λ) : FockOp Λ := ann (x, 1) * ann (x, 0)

/-- `⟨S_x · S_y⟩` in the Gibbs state of the Hubbard Hamiltonian at temperature `T`. -/
noncomputable def spinCorr (τ : Λ → Λ → ℝ) (u T : ℝ) (x y : Λ) : ℂ :=
  expect T⁻¹ (hubbard τ u) (∑ a : Fin 3, spinOp x a * spinOp y a)

/-- The pair correlation matrix `⟨Δ_x† Δ_y⟩`. -/
noncomputable def pairCorr (τ : Λ → Λ → ℝ) (u T : ℝ) : Matrix Λ Λ ℂ := fun x y =>
  expect T⁻¹ (hubbard τ u) ((pairOp x)ᴴ * pairOp y)

/-- The charge correlation `⟨(n_x - 1)(n_y - 1)⟩`. -/
noncomputable def chargeCorr (τ : Λ → Λ → ℝ) (u T : ℝ) (x y : Λ) : ℂ :=
  expect T⁻¹ (hubbard τ u) ((siteNum x - 1) * (siteNum y - 1))

/-- The staggered spin structure factor per site `q_N(U, T)`, for the signs `ε`. -/
noncomputable def orderQ (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (U T : ℝ) : ℂ :=
  ((Fintype.card Λ : ℂ) ^ 2)⁻¹ *
    ∑ x : Λ, ∑ y : Λ, ((ε x * ε y : ℝ) : ℂ) * spinCorr τ U T x y

/-- The pair order `p_N(U, T)` of the attractive model, with interaction `-U`. -/
noncomputable def orderP (τ : Λ → Λ → ℝ) (U T : ℝ) : ℂ :=
  ((Fintype.card Λ : ℂ) ^ 2)⁻¹ * ∑ x : Λ, ∑ y : Λ, pairCorr τ (-U) T x y

/-- The staggered charge order `c_N(U, T)` of the attractive model, with interaction `-U`. -/
noncomputable def orderC (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (U T : ℝ) : ℂ :=
  ((Fintype.card Λ : ℂ) ^ 2)⁻¹ *
    ∑ x : Λ, ∑ y : Λ, ((ε x * ε y : ℝ) : ℂ) * chargeCorr τ (-U) T x y

end ThermalHubbard
