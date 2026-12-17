-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ThermalHubbard.Proofs.CouplingLimit
public import ThermalHubbard.Proofs.Deductions
public import ThermalHubbard.Proofs.Effective

/-!
# The strong-coupling limit of the order parameter, and the Heisenberg antiferromagnet
-/

@[expose] public section

namespace ThermalHubbard

open Matrix Filter Topology
open scoped ComplexOrder

section

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The observable whose expectation is the order parameter. -/
noncomputable def strongObs (ε : Λ → ℝ) : FockOp Λ :=
  ((Fintype.card Λ : ℂ) ^ 2)⁻¹ •
    ∑ x, ∑ y, ((ε x * ε y : ℝ) : ℂ) • ∑ a : Fin 3, spinOp x a * spinOp y a

theorem strong_orderQ_eq (ε : Λ → ℝ) (τ : Λ → Λ → ℝ) (U T : ℝ) :
    orderQ ε τ U T = expect T⁻¹ (hubbard τ U) (strongObs ε) := by
  simp only [orderQ, strongObs, expect_smul, expect_sum, spinCorr]

theorem strong_expect_scale {n : Type*} [Fintype n] [DecidableEq n] (β J : ℝ) (X A : Matrix n n ℂ) :
    expect β ((J : ℂ) • X) A = expect (β * J) X A := by
  have h : gibbsWeight β ((J : ℂ) • X) = gibbsWeight (β * J) X := by
    rw [gibbsWeight, gibbsWeight, smul_smul]
    congr 2
    push_cast
    ring
  rw [expect, gibbs, partitionFn, h, expect, gibbs, partitionFn]

theorem strong_hubbard_eq (w : Λ → Λ → ℝ) (J r : ℝ) :
    hubbard (fun x y => J / r * w x y) (J / r ^ 2) =
      (J : ℂ) • (((r : ℂ) ^ 2)⁻¹ • defectSum + (r : ℂ)⁻¹ • hoppingTerm w) := by
  have hhop : hoppingTerm (fun x y => J / r * w x y) = ((J / r : ℝ) : ℂ) • hoppingTerm w := by
    simp only [hoppingTerm, smul_neg, Finset.smul_sum, smul_smul]
    push_cast
    rfl
  rw [hubbard, hhop, smul_add, smul_smul, smul_smul, add_comm]
  push_cast
  rfl

theorem strong_heisenberg_scale (J : ℝ) (K : Λ → Λ → ℝ) :
    heisenberg (fun x y => J * K x y) = (J : ℂ) • heisenberg K := by
  simp only [heisenberg, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => ?_
  congr 1
  push_cast
  ring

theorem sec_5_strong_coupling_proof (ε : Λ → ℝ) (w : Λ → Λ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hw0 : ∀ x, w x x = 0) (J T : ℝ) (hJ : 0 < J) (hT : 0 < T) :
    Tendsto (fun r : ℝ => orderQ ε (fun x y => J / r * w x y) (J / r ^ 2) T) (𝓝[>] 0)
      (𝓝 (heisenbergOrder ε (fun x y => 4 * J * w x y ^ 2) T)) := by
  have hlim := coupling_limit_expect (embed Λ) embed_isometry defectSum (hoppingTerm w)
    defectSum_isHermitian (hoppingTerm_isHermitian w hw) defectSum_mul_embed defectSum_gap
    (embed_hopping_embed w hw0) (defectSum_mul_hopping_embed w hw0) (T⁻¹ * J)
    (mul_pos (inv_pos.mpr hT) hJ) (strongObs ε)
  have htarget : expect (T⁻¹ * J) (-((embed Λ)ᴴ * hoppingTerm w * hoppingTerm w * embed Λ))
      ((embed Λ)ᴴ * strongObs ε * embed Λ)
        = heisenbergOrder ε (fun x y => 4 * J * w x y ^ 2) T := by
    have hJK : (fun x y => 4 * J * w x y ^ 2) = fun x y => J * (4 * w x y ^ 2) := by
      funext x y
      ring
    have hO : (embed Λ)ᴴ * strongObs ε * embed Λ =
        ((Fintype.card Λ : ℂ) ^ 2)⁻¹ • ∑ a : Fin 3, (∑ x, (ε x : ℂ) • siteSpin x a) ^ 2 :=
      embed_order_embed ε
    rw [effective_hamiltonian w hw hw0, sub_eq_add_neg, ← neg_smul, expect, gibbs_add_smul_one,
      ← expect, heisenbergOrder, hJK, strong_heisenberg_scale J fun x y => 4 * w x y ^ 2,
      strong_expect_scale, hO]
  rw [htarget] at hlim
  refine hlim.congr fun r => ?_
  rw [strong_orderQ_eq, strong_hubbard_eq, strong_expect_scale]

end

theorem strong_sqrt_bounds {s e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (h1 : 1 - e ≤ s) (h2 : s ≤ 1 + e) :
    1 - e ≤ √s ∧ √s ≤ 1 + e := by
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith

theorem thm_1_4_proof {d L : ℕ} [NeZero L] {εd cd U₀ : ℝ} {L₀ : ℕ}
    (h11 : ThermalNeelOrder d εd cd U₀ L₀) (hL : Even L) (hL4 : 4 ≤ L) (hL₀ : L₀ ≤ L)
    (J₀ T : ℝ) (J : Torus d L → Torus d L → ℝ) (hJ₀ : 0 < J₀) (hJ : NearUniform εd J₀ J)
    (hT : 0 < T) (hT' : T ≤ cd * J₀ / 4) :
    (lowerBound d L : ℂ) ≤ heisenbergOrder stagger (onBonds J) T := by
  obtain ⟨⟨he0, he1⟩, -, hmain⟩ := h11
  set s : Torus d L → Torus d L → ℝ := fun x y => √(J x y / J₀) with hs
  have hssymm : ∀ x y, s x y = s y x := fun x y => by simp only [hs, hJ.1 x y]
  have hadj : ∀ x : Torus d L, ¬Adj x x := by
    intro x hx
    have h := (torus_bipartite (d := d) (τ := fun _ _ => (1 : ℝ)) hL (fun _ _ => rfl)).bipartite x x
      (by simp [onBonds, hx])
    rcases torus_stagger_sign x with h' | h' <;> rw [h'] at h <;> norm_num at h
  have hlim := sec_5_strong_coupling_proof stagger (onBonds s) (torus_onBonds_symm hssymm)
    (fun x => by simp [onBonds, hadj x]) (J₀ / 4) T (by positivity) hT
  have hcouple : (fun x y => 4 * (J₀ / 4) * onBonds s x y ^ 2) = onBonds J := by
    funext x y
    by_cases h : Adj x y
    · have hJxy : 0 ≤ J x y / J₀ := by
        have h1 := (hJ.2 x y h).1
        have : 0 ≤ (1 - εd) * J₀ := mul_nonneg (by linarith) hJ₀.le
        exact div_nonneg (this.trans h1) hJ₀.le
      simp only [onBonds, h, ite_true, hs]
      rw [Real.sq_sqrt hJxy]
      field_simp
    · simp [onBonds, h]
  rw [hcouple] at hlim
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (lowerBound d L : ℂ) ≤
      orderQ stagger (fun x y => J₀ / 4 / r * onBonds s x y) (J₀ / 4 / r ^ 2) T := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / (|U₀| + 1) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hr'
    have hr0 : (0 : ℝ) < r := hr
    have ht : 0 < J₀ / 4 / r := by positivity
    have hU : 0 < J₀ / 4 / r ^ 2 := by positivity
    have hhop : (fun x y => J₀ / 4 / r * onBonds s x y)
        = onBonds (fun x y => J₀ / 4 / r * s x y) := by
      funext x y
      by_cases h : Adj x y <;> simp [onBonds, h]
    rw [hhop]
    refine hmain L hL hL4 hL₀ (J₀ / 4 / r) (J₀ / 4 / r ^ 2) T _ ht hU ⟨?_, ?_⟩ ?_ hT ?_
    · intro x y
      exact congrArg (fun z => J₀ / 4 / r * z) (hssymm x y)
    · intro x y h
      have hb := strong_sqrt_bounds (s := J x y / J₀) he0.le (by linarith)
        ((le_div_iff₀ hJ₀).mpr (hJ.2 x y h).1) ((div_le_iff₀ hJ₀).mpr (hJ.2 x y h).2)
      constructor
      · rw [mul_comm (1 - εd)]
        exact mul_le_mul_of_nonneg_left hb.1 ht.le
      · rw [mul_comm (1 + εd)]
        exact mul_le_mul_of_nonneg_left hb.2 ht.le
    · have hratio : J₀ / 4 / r ^ 2 / (J₀ / 4 / r) = 1 / r := by
        field_simp
      rw [hratio]
      have h1 : |U₀| + 1 < 1 / r := (lt_one_div (by positivity) hr0).mpr hr'
      linarith [le_abs_self U₀]
    · have hval : cd * (J₀ / 4 / r) ^ 2 / (J₀ / 4 / r ^ 2) = cd * J₀ / 4 := by
        field_simp
      rw [hval]
      exact hT'
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  have him := (Complex.continuous_im.tendsto _).comp hlim
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · exact ge_of_tendsto hre (hev.mono fun r hr => (Complex.le_def.mp hr).1)
  · refine tendsto_nhds_unique (tendsto_const_nhds) (him.congr' ?_)
    exact hev.mono fun r hr => (Complex.le_def.mp hr).2.symm

end ThermalHubbard
