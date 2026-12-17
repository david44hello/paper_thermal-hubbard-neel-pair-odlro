-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Instances.Matrix
public import ThermalHubbard.Defs.Gibbs

/-!
# The strong-coupling limit of Gibbs weights of finite matrices

Let `E` be an isometry onto the kernel of a positive semidefinite matrix `D` with a gap, and let `K`
be a Hermitian matrix with `Eᴴ K E = 0` and `D K E = K E`. The Gibbs weight of `r⁻² D + r⁻¹ K`
tends, as `r ↓ 0`, to the Gibbs weight of the second-order effective Hamiltonian `-Eᴴ K² E` on
the range of `E`.

The proof has three steps: the Hamiltonians are bounded below uniformly in `r`, their resolvents
converge by an explicit approximate inverse, and the Gibbs weight is a continuous function of the
resolvent.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix Filter Topology
open scoped ComplexOrder

section Aux

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-! ### Continuity of the functional calculus -/

/-- The functional calculus of a continuous function is continuous on Hermitian matrices. -/
theorem climit_tendsto_cfc {X : Type*} {l : Filter X} {a : X → Matrix m m ℂ} {a₀ : Matrix m m ℂ}
    {f : ℝ → ℝ} (hf : Continuous f) (ha : Tendsto a l (𝓝 a₀)) (hH : ∀ᶠ x in l, (a x).IsHermitian)
    (h₀ : a₀.IsHermitian) : Tendsto (fun x => cfc f (a x)) l (𝓝 (cfc f a₀)) := by
  open scoped Matrix.Norms.L2Operator in
  have hb : ∀ᶠ x in l, ‖a x‖ < ‖a₀‖ + 1 :=
    ((continuous_norm.tendsto a₀).comp ha).eventually (gt_mem_nhds (lt_add_one _))
  open scoped Matrix.Norms.L2Operator in
  have hs : ∀ b : Matrix m m ℂ, ‖b‖ ≤ ‖a₀‖ + 1 → spectrum ℝ b ⊆
      Metric.closedBall 0 ((‖a₀‖ + 1) * ‖(1 : Matrix m m ℂ)‖) := fun b hb =>
    (spectrum.subset_closedBall_norm_mul b).trans
      (Metric.closedBall_subset_closedBall (by gcongr))
  open scoped Matrix.Norms.L2Operator in
  exact Filter.Tendsto.cfc (isCompact_closedBall 0 _) f ha (hb.mono fun x hx => hs _ hx.le)
    (hH.mono fun x hx => hx.isSelfAdjoint) (hs _ (by linarith)) h₀.isSelfAdjoint hf.continuousOn

/-- The map `A ↦ E A Eᴴ` of an isometry `E`, as a homomorphism of star algebras without unit. -/
noncomputable def climitConj (E : Matrix m k ℂ) (hE : Eᴴ * E = 1) :
    Matrix k k ℂ →⋆ₙₐ[ℝ] Matrix m m ℂ where
  toFun A := E * A * Eᴴ
  map_smul' c A := by simp
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    have h : ∀ Y : Matrix k m ℂ, Eᴴ * (E * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
    simp only [Matrix.mul_assoc, h]
  map_star' A := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The functional calculus of a function that vanishes at `0` commutes with `A ↦ E A Eᴴ`. -/
theorem climit_cfc_conj (E : Matrix m k ℂ) (hE : Eᴴ * E = 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) {A : Matrix k k ℂ} (hA : A.IsHermitian) :
    cfc f (E * A * Eᴴ) = E * cfc f A * Eᴴ := by
  have hEA : (E * A * Eᴴ).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul Eᴴ hA
  have hc : Continuous (climitConj E hE) := by
    change Continuous fun A : Matrix k k ℂ => E * A * Eᴴ
    fun_prop
  have h := (climitConj E hE).map_cfcₙ f A hf.continuousOn hf0 hc hA.isSelfAdjoint
    hEA.isSelfAdjoint
  rw [cfcₙ_eq_cfc hf.continuousOn hf0, cfcₙ_eq_cfc hf.continuousOn hf0] at h
  exact h.symm

/-! ### The Gibbs weight as a function of the resolvent -/

/-- The function `y ↦ exp(-β (y⁻¹ - z))` for `y > 0`, continued by `0`. -/
noncomputable def climitFun (β z y : ℝ) : ℝ := Real.exp (β * z) * expNegInvGlue (y / β)

theorem climitFun_continuous (β z : ℝ) : Continuous (climitFun β z) := by
  unfold climitFun
  exact continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
    (continuous_id.div_const β))

theorem climitFun_zero (β z : ℝ) : climitFun β z 0 = 0 := by
  simp [climitFun]

theorem climitFun_inv {β : ℝ} (hβ : 0 < β) (z : ℝ) {x : ℝ} (hx : 0 < x) :
    climitFun β z x⁻¹ = Real.exp (-β * (x - z)) := by
  have h : ¬ x⁻¹ / β ≤ 0 := not_le.2 (by positivity)
  rw [climitFun, expNegInvGlue, ite_eq_right h, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The Gibbs weight is a continuous function of the resolvent `(H + z)⁻¹`. -/
theorem climit_gibbsWeight_eq {β : ℝ} (hβ : 0 < β) (z : ℝ) {H : Matrix m m ℂ}
    (hpos : (H + (z : ℂ) • 1).PosDef) :
    gibbsWeight β H = cfc (climitFun β z) (H + (z : ℂ) • 1)⁻¹ := by
  obtain ⟨u, hu⟩ := hpos.isUnit
  have hsa : IsSelfAdjoint (u : Matrix m m ℂ) := hu ▸ hpos.isHermitian.isSelfAdjoint
  have hsp : ∀ x ∈ spectrum ℝ (u : Matrix m m ℂ), 0 < x := by
    intro x hx
    open scoped MatrixOrder in
    open scoped Matrix.Norms.L2Operator in
    exact (hu ▸ hpos.isStrictlyPositive : IsStrictlyPositive (u : Matrix m m ℂ)).spectrum_pos hx
  have hH : ((-β : ℝ) : ℂ) • H = cfc (fun x : ℝ => -β * (x - z)) (u : Matrix m m ℂ) := by
    rw [cfc_const_mul (-β) (fun x : ℝ => x - z) (u : Matrix m m ℂ), cfc_sub (fun x : ℝ => x)
      (fun _ => z) (u : Matrix m m ℂ), cfc_id' ℝ (u : Matrix m m ℂ), cfc_const z (u : Matrix m m ℂ),
      hu, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp
  have hsa' : IsSelfAdjoint (((-β : ℝ) : ℂ) • H) := hH ▸ cfc_predicate _ _
  rw [gibbsWeight, ← hu, ← Matrix.coe_units_inv,
    ← cfc_comp_inv (climitFun β z) u (climitFun_continuous β z).continuousOn hsa]
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.real_exp_eq_normedSpace_exp hsa']
  rw [hH, ← cfc_comp' Real.exp (fun x : ℝ => -β * (x - z)) (u : Matrix m m ℂ)]
  exact cfc_congr fun x hx => (climitFun_inv hβ z (hsp x hx)).symm

/-! ### Lower bounds -/

/-- A Hermitian matrix is bounded below. -/
theorem climit_shift {K : Matrix m m ℂ} (hK : K.IsHermitian) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → (K + (c : ℂ) • 1).PosSemidef := by
  open scoped MatrixOrder in
  open scoped Matrix.Norms.L2Operator in
  have h : ∃ c₀ : ℝ, (K + (c₀ : ℂ) • 1).PosSemidef := by
    refine ⟨‖K‖, ?_⟩
    have h := IsSelfAdjoint.neg_algebraMap_norm_le_self K hK.isSelfAdjoint
    rw [Matrix.le_iff, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at h
    convert h using 2
  obtain ⟨c₀, h⟩ := h
  refine ⟨c₀, fun c hc => ?_⟩
  have h1 : (((c - c₀ : ℝ) : ℂ) • (1 : Matrix m m ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hc)
  convert h.add h1 using 1
  push_cast
  module

/-- The completion of the square behind the uniform lower bound. -/
theorem climit_square {D K P : Matrix m m ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (hK : Kᴴ = K)
    (hPK : P * (K * P) = 0) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    ((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K + z • 1 =
      ((r ^ 2)⁻¹ : ℂ) • (D - (1 / 2 : ℂ) • (1 - P))
        + (((r : ℂ)⁻¹ / 2) • (1 - P) + (2 : ℂ) • (K * P))ᴴ
          * (((r : ℂ)⁻¹ / 2) • (1 - P) + (2 : ℂ) • (K * P))
        + ((r : ℂ)⁻¹) • ((1 - P)ᴴ * (K + ((r : ℂ)⁻¹ / 4) • 1) * (1 - P))
        + (-((4 : ℂ) • (P * (K * (K * P)))) + (z - 1) • 1) + 1 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs : star ((r : ℂ)⁻¹ / 2) = (r : ℂ)⁻¹ / 2 := by simp
  have hs2 : star (2 : ℂ) = 2 := by simp
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_mul, hP, hK, hs, hs2, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hPP, hPK, smul_zero, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- The Hamiltonians `r⁻² D + r⁻¹ K` are bounded below uniformly for small `r > 0`. -/
theorem climit_lower {D K P : Matrix m m ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (hK : Kᴴ = K)
    (hPK : P * (K * P) = 0) (hgap : (D - (1 / 2 : ℂ) • (1 - P)).PosSemidef) :
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K + (z : ℂ) • 1).PosDef := by
  obtain ⟨c₀, hc₀⟩ := climit_shift (K := K) hK
  obtain ⟨c₁, hc₁⟩ := climit_shift (K := -((4 : ℂ) • (P * (K * (K * P))))) (by
    simp [Matrix.IsHermitian, conjTranspose_mul, hP, hK, Matrix.mul_assoc])
  refine ⟨c₁ + 1, fun z hz => ?_⟩
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 4 * c₀ ≤ r⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  rw [climit_square hP hPP hK hPK hr0.ne' (z : ℂ)]
  have h1 := hgap.smul (show (0 : ℂ) ≤ ((r ^ 2)⁻¹ : ℂ) by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ (r ^ 2)⁻¹))
  have h2 := Matrix.posSemidef_conjTranspose_mul_self
    (((r : ℂ)⁻¹ / 2) • (1 - P) + (2 : ℂ) • (K * P))
  have h3 := ((hc₀ (r⁻¹ / 4) (by linarith)).conjTranspose_mul_mul_same (1 - P)).smul
    (show (0 : ℂ) ≤ (r : ℂ)⁻¹ by exact_mod_cast (by positivity : (0 : ℝ) ≤ r⁻¹))
  have h4 := hc₁ (z - 1) (by linarith)
  push_cast at h3 h4
  exact Matrix.PosDef.posSemidef_add (((h1.add h2).add h3).add h4) Matrix.PosDef.one

/-! ### The limit of the resolvents -/

/-- If `A B` tends to `1` and `B` tends to `W`, then `A⁻¹` tends to `W`. -/
theorem climit_tendsto_inv {X : Type*} {l : Filter X} {A B N : X → Matrix m m ℂ}
    {W : Matrix m m ℂ} (hAB : ∀ᶠ x in l, A x * B x = N x) (hB : Tendsto B l (𝓝 W))
    (hN : Tendsto N l (𝓝 1)) : Tendsto (fun x => (A x)⁻¹) l (𝓝 W) := by
  have hinv : Tendsto (fun x => (N x)⁻¹) l (𝓝 1) := by
    have hc : ContinuousAt (Inv.inv : Matrix m m ℂ → Matrix m m ℂ) 1 := by
      refine continuousAt_matrix_inv 1 ?_
      rw [Ring.inverse_eq_inv', det_one]
      exact continuousAt_inv₀ one_ne_zero
    simpa [Function.comp_def] using hc.tendsto.comp hN
  have hdet : ∀ᶠ x in l, (N x).det ≠ 0 := by
    have hd : Tendsto (fun x => (N x).det) l (𝓝 1) := by
      simpa [Function.comp_def] using
      ((continuous_id.matrix_det (R := ℂ)).tendsto (1 : Matrix m m ℂ)).comp hN
    exact hd.eventually_ne one_ne_zero
  have hlim : Tendsto (fun x => B x * (N x)⁻¹) l (𝓝 W) := by
    simpa using hB.mul hinv
  refine hlim.congr' ?_
  filter_upwards [hAB, hdet] with x hx hd
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, hx, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)]

/-- The approximate inverse of `r⁻² D + r⁻¹ K + z`, with its explicit error term. -/
theorem climit_approx {D K P M W : Matrix m m ℂ} {z : ℂ} (h1 : D * W = 0)
    (h2 : D * (K * W) = K * W) (h3 : D * M = 1 - P) (h4 : P * (K * (K * W)) = z • W - P)
    {r : ℝ} (hr : r ≠ 0) :
    (((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K + z • 1) *
        (W - (r : ℂ) • (K * W) + ((r : ℂ) ^ 2) • (M * (K * (K * W))) + ((r : ℂ) ^ 2) • M) =
      1 + (r : ℂ) • (K * (M * (K * (K * W))) + K * M - z • (K * W)
        + (r : ℂ) • (z • (M * (K * (K * W))) + z • M)) := by
  have h3' : ∀ Y : Matrix m m ℂ, D * (M * Y) = Y - P * Y := fun Y => by
    rw [← Matrix.mul_assoc, h3, Matrix.sub_mul, Matrix.one_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, h1, h2, h3, h3', h4, smul_add, smul_sub, smul_zero, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- A right inverse of `D` on the complement of its kernel. -/
theorem climit_exists_pinv {D P : Matrix m m ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hD : Dᴴ = D) (hDP : D * P = 0) (hgap : (D - (1 / 2 : ℂ) • (1 - P)).PosSemidef) :
    ∃ M : Matrix m m ℂ, D * M = 1 - P := by
  have hPD : P * D = 0 := by
    have h := congrArg conjTranspose hDP
    rwa [conjTranspose_mul, hP, hD, conjTranspose_zero] at h
  have hpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at h
  have hpos : (D + P).PosDef := by
    have h1 : ((1 / 2 : ℂ) • P).PosSemidef := hpsd.smul (by positivity)
    have h2 : ((1 / 2 : ℂ) • (1 : Matrix m m ℂ)).PosDef := Matrix.PosDef.one.smul (by positivity)
    convert Matrix.PosDef.posSemidef_add (hgap.add h1) h2 using 1
    module
  have hdet : IsUnit (D + P).det := (Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit
  have hPinv : P * (D + P)⁻¹ = P := by
    have h : P * (D + P) = P := by rw [Matrix.mul_add, hPD, hPP, zero_add]
    calc P * (D + P)⁻¹ = P * (D + P) * (D + P)⁻¹ := by rw [h]
      _ = P := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  refine ⟨(D + P)⁻¹ * (1 - P), ?_⟩
  have hDinv : D * (D + P)⁻¹ = 1 - P := by
    have h := Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, hPinv] at h
    exact eq_sub_of_add_eq h
  rw [← Matrix.mul_assoc, hDinv, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    hPP, sub_self, sub_zero]

end Aux

/-! ### The limit of the Gibbs weights -/

/-- The strong-coupling limit of the Gibbs weight. -/
theorem coupling_limit {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix m k ℂ) (hE : Eᴴ * E = 1) (D K : Matrix m m ℂ) (hD : D.IsHermitian)
    (hK : K.IsHermitian) (hDE : D * E = 0) (hgap : (D - (1 / 2 : ℂ) • (1 - E * Eᴴ)).PosSemidef)
    (hKE : Eᴴ * K * E = 0) (hDK : D * (K * E) = K * E) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun r : ℝ => gibbsWeight β (((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K)) (𝓝[>] 0)
      (𝓝 (E * gibbsWeight β (-(Eᴴ * K * K * E)) * Eᴴ)) := by
  have hEE : ∀ Y : Matrix k m ℂ, Eᴴ * (E * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
  have hP : (E * Eᴴ)ᴴ = E * Eᴴ := by simp
  have hPP : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by rw [Matrix.mul_assoc, hEE]
  have hPK : E * Eᴴ * (K * (E * Eᴴ)) = 0 := by
    have h : E * Eᴴ * (K * (E * Eᴴ)) = E * (Eᴴ * K * E) * Eᴴ := by simp only [Matrix.mul_assoc]
    rw [h, hKE, Matrix.mul_zero, Matrix.zero_mul]
  have hDP : D * (E * Eᴴ) = 0 := by rw [← Matrix.mul_assoc, hDE, Matrix.zero_mul]
  have hX : (-(Eᴴ * K * K * E)).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_mul, hK.eq, Matrix.mul_assoc]
  obtain ⟨z₀, hz₀⟩ := climit_lower hP hPP hK.eq hPK hgap
  obtain ⟨z₁, hz₁⟩ := climit_shift hX
  obtain ⟨M, hM⟩ := climit_exists_pinv hP hPP hD.eq hDP hgap
  set z : ℝ := max z₀ (z₁ + 1) with hz
  have hXpos : (-(Eᴴ * K * K * E) + (z : ℂ) • 1).PosDef := by
    have h := Matrix.PosDef.posSemidef_add
      (hz₁ (z - 1) (by linarith [le_max_right z₀ (z₁ + 1)])) Matrix.PosDef.one
    convert h using 1
    push_cast
    module
  have hHpos := hz₀ z (le_max_left _ _)
  set X : Matrix k k ℂ := -(Eᴴ * K * K * E) with hXdef
  set g : Matrix k k ℂ := (X + (z : ℂ) • 1)⁻¹ with hg
  have hXg : X * g = 1 - (z : ℂ) • g := by
    have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hXpos.isUnit)
    rw [← hg, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h
  have h1 : D * (E * g * Eᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDE, Matrix.zero_mul, Matrix.zero_mul]
  have h2 : D * (K * (E * g * Eᴴ)) = K * (E * g * Eᴴ) := by
    have h : K * (E * g * Eᴴ) = K * E * (g * Eᴴ) := by simp only [Matrix.mul_assoc]
    rw [h, ← Matrix.mul_assoc D, hDK]
  have h4 : E * Eᴴ * (K * (K * (E * g * Eᴴ))) = (z : ℂ) • (E * g * Eᴴ) - E * Eᴴ := by
    have h : E * Eᴴ * (K * (K * (E * g * Eᴴ))) = -(E * (X * g) * Eᴴ) := by
      simp only [hXdef, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [h, hXg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      neg_sub]
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hres : Tendsto
      (fun r : ℝ => (((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K + (z : ℂ) • 1)⁻¹) (𝓝[>] 0)
      (𝓝 (E * g * Eᴴ)) := by
    refine climit_tendsto_inv (Filter.eventually_of_mem self_mem_nhdsWithin
      fun r hr => climit_approx h1 h2 hM h4 (ne_of_gt hr)) ?_ ?_
    · have h := (((tendsto_const_nhds (x := E * g * Eᴴ)).sub
        (hr.smul_const (K * (E * g * Eᴴ)))).add
        ((hr.pow 2).smul_const (M * (K * (K * (E * g * Eᴴ)))))).add ((hr.pow 2).smul_const M)
      simpa using h
    · have h := (tendsto_const_nhds (x := (1 : Matrix m m ℂ))).add (hr.smul
        ((tendsto_const_nhds (x := K * (M * (K * (K * (E * g * Eᴴ)))) + K * M
          - (z : ℂ) • (K * (E * g * Eᴴ)))).add
        (hr.smul_const ((z : ℂ) • (M * (K * (K * (E * g * Eᴴ)))) + (z : ℂ) • M))))
      simpa using h
  have hgH : g.IsHermitian := hXpos.isHermitian.inv
  have hEg : (E * g * Eᴴ).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul Eᴴ hgH
  have hlim := climit_tendsto_cfc (climitFun_continuous β z) hres
    (hHpos.mono fun r hr => hr.isHermitian.inv) hEg
  rw [climit_cfc_conj E hE (climitFun_continuous β z) (climitFun_zero β z) hgH, hg,
    ← climit_gibbsWeight_eq hβ z hXpos] at hlim
  refine hlim.congr' ?_
  filter_upwards [hHpos] with r hr
  exact (climit_gibbsWeight_eq hβ z hr).symm

/-- The Gibbs weight of a Hermitian matrix has a nonzero trace. -/
theorem climit_partitionFn_ne_zero {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] (β : ℝ)
    {X : Matrix k k ℂ} (hX : X.IsHermitian) : partitionFn β X ≠ 0 := by
  have hY : (((-β / 2 : ℝ) : ℂ) • X).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_smul, hX.eq]
  have h : gibbsWeight β X = (NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • X))ᴴ *
      NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • X) := by
    rw [← Matrix.exp_conjTranspose, hY.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
      ← add_smul, gibbsWeight]
    congr 2
    push_cast
    ring
  have hpos : (gibbsWeight β X).PosDef := by
    rw [h]
    refine (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.2 ?_
    exact (Matrix.isUnit_exp _).star.mul (Matrix.isUnit_exp _)
  exact hpos.trace_pos.ne'

/-- The strong-coupling limit of the Gibbs expectation. -/
theorem coupling_limit_expect {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [Nonempty k]
    (E : Matrix m k ℂ) (hE : Eᴴ * E = 1) (D K : Matrix m m ℂ) (hD : D.IsHermitian)
    (hK : K.IsHermitian) (hDE : D * E = 0) (hgap : (D - (1 / 2 : ℂ) • (1 - E * Eᴴ)).PosSemidef)
    (hKE : Eᴴ * K * E = 0) (hDK : D * (K * E) = K * E) (β : ℝ) (hβ : 0 < β) (A : Matrix m m ℂ) :
    Tendsto (fun r : ℝ => expect β (((r ^ 2)⁻¹ : ℂ) • D + ((r : ℂ)⁻¹) • K) A) (𝓝[>] 0)
      (𝓝 (expect β (-(Eᴴ * K * K * E)) (Eᴴ * A * E))) := by
  have hX : (-(Eᴴ * K * K * E)).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_mul, hK.eq, Matrix.mul_assoc]
  have hlim := coupling_limit E hE D K hD hK hDE hgap hKE hDK β hβ
  have htr : ∀ B : Matrix m m ℂ, Continuous fun W : Matrix m m ℂ => (W * B).trace := fun B =>
    (continuous_id.matrix_mul continuous_const).matrix_trace
  have hZ := ((htr 1).tendsto _).comp hlim
  have hA := ((htr A).tendsto _).comp hlim
  have e1 : (E * gibbsWeight β (-(Eᴴ * K * K * E)) * Eᴴ * 1).trace =
      partitionFn β (-(Eᴴ * K * K * E)) := by
    rw [Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul, partitionFn]
  have e2 : (E * gibbsWeight β (-(Eᴴ * K * K * E)) * Eᴴ * A).trace =
      (gibbsWeight β (-(Eᴴ * K * K * E)) * (Eᴴ * A * E)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1] at hZ
  rw [e2] at hA
  have h := (hZ.inv₀ (climit_partitionFn_ne_zero β hX)).mul hA
  simpa [Function.comp_def, expect, gibbs, partitionFn, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul] using h

end ThermalHubbard
