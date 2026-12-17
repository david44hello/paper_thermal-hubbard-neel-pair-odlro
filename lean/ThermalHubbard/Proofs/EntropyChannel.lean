-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import ThermalHubbard.Defs.Gibbs
public import ThermalHubbard.Proofs.GibbsBasic

/-!
# The entropy of a state after a channel with finitely many Kraus operators

All entropy inequalities here come from one weighted scalar inequality, `krs_klein_sum`. The weights
are the squared matrix elements of the Kraus operators between the eigenvectors of two states.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix
open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The scalar form of Klein's inequality, with a weight `p`. -/
theorem krs_scalar {p r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (h0 : s = 0 → p * r = 0) :
    p * r - p * s ≤ p * (r * Real.log r) - p * r * Real.log s := by
  rcases hs.eq_or_lt with hs0 | hs0
  · have h := h0 hs0.symm
    rw [← mul_assoc, h, ← hs0]
    simp
  · rcases hr.eq_or_lt with hr0 | hr0
    · rw [← hr0]
      simp only [mul_zero, zero_mul, sub_zero, zero_sub, neg_nonpos]
      positivity
    · have h1 : Real.log (s / r) ≤ s / r - 1 := Real.log_le_sub_one_of_pos (div_pos hs0 hr0)
      rw [Real.log_div hs0.ne' hr0.ne'] at h1
      have h2 : r * (Real.log s - Real.log r) ≤ r * (s / r - 1) :=
        mul_le_mul_of_nonneg_left h1 hr0.le
      have h3 : r * (s / r - 1) = s - r := by field_simp
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 hp
      linarith

omit [DecidableEq n] in
/-- Klein's inequality for two spectra and a matrix of weights with column sums `1` and row sums at
most `1`. -/
theorem krs_klein_sum {ι : Type*} [Fintype ι] (P : ι → n → ℝ) (r : n → ℝ) (s : ι → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a, P a b = 1) (hrow : ∀ a, ∑ b, P a b ≤ 1)
    (hr : ∀ b, 0 ≤ r b) (hs : ∀ a, 0 ≤ s a) (h0 : ∀ a b, s a = 0 → P a b * r b = 0) :
    ∑ b, r b - ∑ a, s a ≤
      ∑ b, r b * Real.log (r b) - ∑ a, (∑ b, P a b * r b) * Real.log (s a) := by
  have key : ∑ a, ∑ b, (P a b * r b - P a b * s a) ≤
      ∑ a, ∑ b, (P a b * (r b * Real.log (r b)) - P a b * r b * Real.log (s a)) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      krs_scalar (hP a b) (hr b) (hs a) (h0 a b)
  have hc : ∀ f : n → ℝ, ∑ a, ∑ b, P a b * f b = ∑ b, f b := fun f => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hcol, one_mul]
  have hs' : ∑ a, ∑ b, P a b * s a ≤ ∑ a, s a :=
    Finset.sum_le_sum fun a _ => by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (hs a) (hrow a)
  simp only [Finset.sum_sub_distrib] at key
  rw [hc r, hc fun b => r b * Real.log (r b)] at key
  simp only [← Finset.sum_mul] at key
  simp only [← Finset.sum_mul] at hs'
  linarith

omit [DecidableEq n] in
/-- The diagonal entries of `L Lᴴ` are the row sums of the squared matrix elements. -/
theorem krs_mul_conjTranspose_diag (L : Matrix n n ℂ) (a : n) :
    (L * Lᴴ) a a = ((∑ b, Complex.normSq (L a b) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]

omit [DecidableEq κ] in
theorem krs_col_sum (L : κ → Matrix n n ℂ) (hL : ∑ k, (L k)ᴴ * L k = 1) (b : n) :
    ∑ k, ∑ a, Complex.normSq (L k a b) = 1 := by
  have h := congrFun (congrFun hL b) b
  rw [Matrix.sum_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ k, ∑ a, Complex.normSq (L k a b) : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  exact_mod_cast h2

omit [DecidableEq κ] in
/-- Each Kraus operator is a contraction, so the rows of its matrix have norm at most `1`. -/
theorem krs_row_le (L : κ → Matrix n n ℂ) (hL : ∑ k, (L k)ᴴ * L k = 1) (k : κ) (a : n) :
    ∑ b, Complex.normSq (L k a b) ≤ 1 := by
  set x : ℝ := ∑ b, Complex.normSq (L k a b) with hx
  set X : Matrix n n ℂ := L k * (L k)ᴴ with hX
  have hdiag : X a a = (x : ℂ) := krs_mul_conjTranspose_diag (L k) a
  have hXH : Xᴴ = X := by rw [hX, conjTranspose_mul, conjTranspose_conjTranspose]
  have hexp : X = ∑ j, (L k * (L j)ᴴ) * (L k * (L j)ᴴ)ᴴ := by
    calc X = L k * (∑ j, (L j)ᴴ * L j) * (L k)ᴴ := by rw [hL, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
  have hreal : x = ∑ j, ∑ b, Complex.normSq ((L k * (L j)ᴴ) a b) := by
    have h := congrFun (congrFun hexp a) a
    rw [hdiag, Matrix.sum_apply] at h
    simp only [krs_mul_conjTranspose_diag] at h
    exact_mod_cast h
  have hle : x * x ≤ x := by
    have h1 : Complex.normSq (X a a) ≤ ∑ b, Complex.normSq (X a b) :=
      Finset.single_le_sum (f := fun b => Complex.normSq (X a b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
    have h2 : ∑ b, Complex.normSq (X a b) ≤ ∑ j, ∑ b, Complex.normSq ((L k * (L j)ᴴ) a b) :=
      Finset.single_le_sum (f := fun j => ∑ b, Complex.normSq ((L k * (L j)ᴴ) a b))
        (fun j _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
    rw [hdiag, Complex.normSq_ofReal] at h1
    rw [← hreal] at h2
    exact h1.trans h2
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The eigenvector matrix of a Hermitian matrix. -/
noncomputable def krsVec {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ)

theorem krsVec_conj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) : (krsVec hA)ᴴ * krsVec hA = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem krsVec_mul_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) : krsVec hA * (krsVec hA)ᴴ = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

theorem krs_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = krsVec hA * diagonal (fun b => (hA.eigenvalues b : ℂ)) * (krsVec hA)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem krs_matLog {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matLog A =
      krsVec hA * diagonal (fun b => (Real.log (hA.eigenvalues b) : ℂ)) * (krsVec hA)ᴴ := by
  rw [matLog, hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The diagonal of `B ρ Bᴴ` in terms of the spectrum of `ρ`. -/
theorem krs_sandwich_diag {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (B : Matrix n n ℂ) (a : n) :
    (B * ρ * Bᴴ) a a =
      ((∑ b, Complex.normSq ((B * krsVec hρ) a b) * hρ.eigenvalues b : ℝ) : ℂ) := by
  have h : B * ρ * Bᴴ =
      B * krsVec hρ * diagonal (fun b => (hρ.eigenvalues b : ℂ)) * (B * krsVec hρ)ᴴ := by
    conv_lhs => rw [krs_spectral hρ]
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj]

theorem krs_conj_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (krsVec hA)ᴴ * A * krsVec hA = diagonal (fun b => (hA.eigenvalues b : ℂ)) := by
  calc (krsVec hA)ᴴ * A * krsVec hA
      = (krsVec hA)ᴴ * (krsVec hA * diagonal (fun b => (hA.eigenvalues b : ℂ)) * (krsVec hA)ᴴ) *
          krsVec hA := congrArg (fun X => (krsVec hA)ᴴ * X * krsVec hA) (krs_spectral hA)
    _ = ((krsVec hA)ᴴ * krsVec hA) * diagonal (fun b => (hA.eigenvalues b : ℂ)) *
          ((krsVec hA)ᴴ * krsVec hA) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [krsVec_conj_mul, Matrix.one_mul, Matrix.mul_one]

theorem krs_trace_mul_matLog (A : Matrix n n ℂ) {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    (A * matLog B).trace =
      ∑ a, ((krsVec hB)ᴴ * A * krsVec hB) a a * (Real.log (hB.eigenvalues a) : ℂ) := by
  rw [krs_matLog hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]

theorem krs_entropy_eq {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    entropy ρ = -∑ b, hρ.eigenvalues b * Real.log (hρ.eigenvalues b) := by
  rw [entropy, krs_trace_mul_matLog ρ hρ, krs_conj_self]
  simp only [diagonal_apply_eq]
  congr 1
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem krs_sum_eigenvalues {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (h1 : ρ.trace = 1) :
    ∑ b, hρ.eigenvalues b = 1 := by
  have h := hρ.trace_eq_sum_eigenvalues
  rw [h1] at h
  have h2 : ((∑ b, hρ.eigenvalues b : ℝ) : ℂ) = 1 := by
    rw [h, Complex.ofReal_sum]
    rfl
  exact Complex.ofReal_eq_one.mp h2

set_option linter.unusedSectionVars false in
theorem kraus_isDensity (K : κ → Matrix n n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) : IsDensity (∑ k, K k * ρ * (K k)ᴴ) := by
  refine ⟨Matrix.posSemidef_sum _ fun k _ => hρ.posSemidef.mul_mul_conjTranspose_same (K k), ?_⟩
  calc (∑ k, K k * ρ * (K k)ᴴ).trace = ((∑ k, (K k)ᴴ * K k) * ρ).trace := by
        rw [trace_sum, Matrix.sum_mul, trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [trace_mul_comm, Matrix.mul_assoc]
    _ = 1 := by rw [hK, Matrix.one_mul, hρ.trace_eq_one]

theorem entropy_le_kraus [Nonempty κ] (K : κ → Matrix n n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) :
    entropy ρ ≤ entropy (∑ k, K k * ρ * (K k)ᴴ) + Real.log (Fintype.card κ) := by
  have hσ := kraus_isDensity K hK ρ hρ
  set σ := ∑ k, K k * ρ * (K k)ᴴ with hσdef
  have hρH := hρ.posSemidef.isHermitian
  have hσH := hσ.posSemidef.isHermitian
  set r := hρH.eigenvalues with hr
  set s := hσH.eigenvalues with hs
  have hr0 : ∀ b, 0 ≤ r b := hρ.posSemidef.eigenvalues_nonneg
  have hs0 : ∀ a, 0 ≤ s a := hσ.posSemidef.eigenvalues_nonneg
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  -- the Kraus operators between the two eigenbases
  set L : κ → Matrix n n ℂ := fun k => (krsVec hσH)ᴴ * K k * krsVec hρH with hLdef
  have hL : ∑ k, (L k)ᴴ * L k = 1 := by
    calc ∑ k, (L k)ᴴ * L k = (krsVec hρH)ᴴ * (∑ k, (K k)ᴴ * K k) * krsVec hρH := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hLdef, conjTranspose_mul, conjTranspose_conjTranspose]
          calc _ = (krsVec hρH)ᴴ *
                ((K k)ᴴ * ((krsVec hσH * (krsVec hσH)ᴴ) * (K k * krsVec hρH))) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [krsVec_mul_conj, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK, Matrix.mul_one, krsVec_conj_mul]
  -- the spectrum of the output state
  have hspec : ∀ a, ∑ k, ∑ b, Complex.normSq (L k a b) * r b = s a := fun a => by
    have h1 : (krsVec hσH)ᴴ * σ * krsVec hσH =
        ∑ k, ((krsVec hσH)ᴴ * K k) * ρ * ((krsVec hσH)ᴴ * K k)ᴴ := by
      refine (congrArg (fun X => (krsVec hσH)ᴴ * X * krsVec hσH) hσdef).trans ?_
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 a) a
    rw [krs_conj_self, diagonal_apply_eq, Matrix.sum_apply] at h2
    simp only [krs_sandwich_diag hρH] at h2
    exact_mod_cast h2.symm
  have hklein := krs_klein_sum (ι := κ × n) (fun p b => Complex.normSq (L p.1 p.2 b)) r
    (fun p => s p.2 / Fintype.card κ) (fun _ _ => Complex.normSq_nonneg _)
    (fun b => by rw [Fintype.sum_prod_type]; exact krs_col_sum L hL b)
    (fun p => krs_row_le L hL p.1 p.2) hr0 (fun p => div_nonneg (hs0 _) hc.le)
    (fun p b h => by
      have hsa : s p.2 = 0 := by
        rcases div_eq_zero_iff.mp h with h | h
        · exact h
        · exact absurd h hc.ne'
      have hnn : ∀ k b, 0 ≤ Complex.normSq (L k p.2 b) * r b := fun k b =>
        mul_nonneg (Complex.normSq_nonneg _) (hr0 b)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Finset.sum_nonneg fun b _ => hnn k b)).mp ((hspec p.2).trans hsa) p.1
        (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn p.1 b)).mp h1 b (Finset.mem_univ _))
  have hsum_s : ∑ p : κ × n, s p.2 / Fintype.card κ = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, hs, krs_sum_eigenvalues hσH hσ.trace_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hlog : ∑ p : κ × n, (∑ b, Complex.normSq (L p.1 p.2 b) * r b) *
      Real.log (s p.2 / Fintype.card κ) =
        ∑ a, s a * Real.log (s a) - Real.log (Fintype.card κ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, hspec]
    have hterm : ∀ a, s a * Real.log (s a / Fintype.card κ) =
        s a * Real.log (s a) - s a * Real.log (Fintype.card κ) := fun a => by
      rcases eq_or_ne (s a) 0 with h | h
      · rw [h]; simp
      · rw [Real.log_div h hc.ne', mul_sub]
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hs, krs_sum_eigenvalues hσH hσ.trace_eq_one, one_mul]
  rw [hsum_s, hlog, hr, krs_sum_eigenvalues hρH hρ.trace_eq_one] at hklein
  rw [krs_entropy_eq hρH, krs_entropy_eq hσH]
  linarith

/-- The relative entropy to a positive definite density matrix is nonnegative. -/
theorem krs_relEntropy_nonneg {σ γ : Matrix n n ℂ} (hσ : IsDensity σ) (hγ : γ.PosDef)
    (hγ1 : γ.trace = 1) : 0 ≤ relEntropy σ γ := by
  have hσH := hσ.posSemidef.isHermitian
  have hγH := hγ.isHermitian
  set L : Unit → Matrix n n ℂ := fun _ => (krsVec hγH)ᴴ * krsVec hσH with hLdef
  have hL : ∑ k, (L k)ᴴ * L k = 1 := by
    rw [Fintype.sum_unique]
    simp only [hLdef, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (krsVec hσH)ᴴ * ((krsVec hγH * (krsVec hγH)ᴴ) * krsVec hσH) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [krsVec_mul_conj, Matrix.one_mul, krsVec_conj_mul]
  have hklein := krs_klein_sum (fun a b => Complex.normSq (L () a b)) hσH.eigenvalues
    hγH.eigenvalues (fun _ _ => Complex.normSq_nonneg _)
    (fun b => by simpa using krs_col_sum L hL b) (krs_row_le L hL ())
    hσ.posSemidef.eigenvalues_nonneg (fun a => (hγ.eigenvalues_pos a).le)
    (fun a b h => absurd h (hγ.eigenvalues_pos a).ne')
  have hcross : (σ * matLog γ).trace.re =
      ∑ a, (∑ b, Complex.normSq (L () a b) * hσH.eigenvalues b) *
        Real.log (hγH.eigenvalues a) := by
    rw [krs_trace_mul_matLog σ hγH, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := krs_sandwich_diag hσH (krsVec hγH)ᴴ a
    rw [conjTranspose_conjTranspose] at h
    rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hself := krs_entropy_eq hσH
  rw [entropy] at hself
  rw [krs_sum_eigenvalues hσH hσ.trace_eq_one, krs_sum_eigenvalues hγH hγ1, ← hcross] at hklein
  rw [relEntropy, trace_sub, Complex.sub_re]
  linarith

theorem krs_gibbs_posDef [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbs β H).PosDef :=
  (gibbsWeight_posDef β hH).smul (inv_pos.mpr (partitionFn_pos β hH))

open scoped Matrix.Norms.L2Operator in
/-- The functional calculus logarithm inverts the exponential on Hermitian matrices. -/
theorem krs_matLog_exp {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    matLog (NormedSpace.exp X) = X :=
  CFC.log_exp X hX

/-- The logarithm of a Gibbs state is `-β H - log Z`. -/
theorem krs_matLog_gibbs [Nonempty n] (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    matLog (gibbs β H) =
      ((-β : ℝ) : ℂ) • H - ((Real.log (partitionFn β H).re : ℝ) : ℂ) • 1 := by
  set z : ℝ := (partitionFn β H).re with hz
  have hpos := Complex.pos_iff.mp (partitionFn_pos β hH)
  have hZ : partitionFn β H = (z : ℂ) := Complex.ext rfl (by simpa using hpos.2.symm)
  set X : Matrix n n ℂ := ((-β : ℝ) : ℂ) • H - ((Real.log z : ℝ) : ℂ) • 1 with hXdef
  have hX : X.IsHermitian := by
    rw [Matrix.IsHermitian, hXdef, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      hH.eq, conjTranspose_one]
    simp
  have hexp : NormedSpace.exp X = gibbs β H := by
    have h := gibbsWeight_add_smul_one (-1) (((-β : ℝ) : ℂ) • H) (-((Real.log z : ℝ) : ℂ))
    have h1 : gibbsWeight (-1) (((-β : ℝ) : ℂ) • H + (-((Real.log z : ℝ) : ℂ)) • 1) =
        NormedSpace.exp X := by
      rw [gibbsWeight, hXdef, neg_smul, ← sub_eq_add_neg]
      simp
    have h2 : gibbsWeight (-1) (((-β : ℝ) : ℂ) • H) = gibbsWeight β H := by
      rw [gibbsWeight, gibbsWeight]
      simp
    rw [h1, h2] at h
    rw [h, gibbs, hZ]
    congr 1
    have h3 : -((-1 : ℝ) : ℂ) * -((Real.log z : ℝ) : ℂ) = ((-Real.log z : ℝ) : ℂ) := by
      push_cast; ring
    rw [h3, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hpos.1, Complex.ofReal_inv]
  rw [← hexp, krs_matLog_exp hX]

/-- The relative entropy to a Gibbs state is `β` times the free energy plus `log Z`. -/
theorem krs_relEntropy_gibbs [Nonempty n] (β : ℝ) {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : IsDensity ρ) :
    relEntropy ρ (gibbs β H) =
      β * (ρ * H).trace.re - entropy ρ + Real.log (partitionFn β H).re := by
  rw [relEntropy, krs_matLog_gibbs β hH, trace_sub, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
    Matrix.mul_smul, trace_smul, trace_smul, Matrix.mul_one, hρ.trace_eq_one, entropy]
  simp only [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
  ring

/-- The Gibbs state minimizes the free energy. -/
theorem free_energy_min [Nonempty n] (β : ℝ) (hβ : 0 < β) (H ρ σ : Matrix n n ℂ)
    (hH : H.IsHermitian) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ((ρ * H).trace.re - β⁻¹ * entropy ρ) - ((σ * H).trace.re - β⁻¹ * entropy σ) ≤
      β⁻¹ * relEntropy ρ (gibbs β H) := by
  have h0 := krs_relEntropy_nonneg hσ (krs_gibbs_posDef β hH) (trace_gibbs β hH)
  rw [krs_relEntropy_gibbs β hH hσ] at h0
  rw [krs_relEntropy_gibbs β hH hρ]
  have h1 := mul_nonneg (inv_pos.mpr hβ).le h0
  have h2 : ∀ x y z : ℝ, β⁻¹ * (β * x - y + z) = x - β⁻¹ * y + β⁻¹ * z := fun x y z => by
    field_simp
  rw [h2] at h1 ⊢
  linarith

end ThermalHubbard
