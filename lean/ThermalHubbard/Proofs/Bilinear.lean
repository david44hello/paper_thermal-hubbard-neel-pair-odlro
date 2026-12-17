-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import ThermalHubbard.Proofs.Car

/-!
# Bilinear fermion operators

`bil a = ∑ a_{kl} c_k† c_l` is the second quantization of a one-particle matrix `a`. It is linear, it
respects adjoints and commutators, and the hopping term, the spin operators and the site number
operators have this form. The file also proves that the Hubbard Hamiltonian is Hermitian.
-/

@[expose] public section

namespace ThermalHubbard

open Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The bilinear operator `∑ a_{kl} c_k† c_l` of a one-particle matrix `a`. -/
noncomputable def bil (a : Matrix (Mode Λ) (Mode Λ) ℂ) : FockOp Λ :=
  ∑ k, ∑ l, a k l • (cre k * ann l)

theorem bil_add (a b : Matrix (Mode Λ) (Mode Λ) ℂ) : bil (a + b) = bil a + bil b := by
  simp only [bil, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem bil_smul (c : ℂ) (a : Matrix (Mode Λ) (Mode Λ) ℂ) : bil (c • a) = c • bil a := by
  simp only [bil, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem bil_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Mode Λ) (Mode Λ) ℂ) :
    bil (∑ i ∈ s, f i) = ∑ i ∈ s, bil (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bil_add, ih]

theorem car_cre_conjTranspose (m : Mode Λ) : (cre m)ᴴ = ann m := conjTranspose_conjTranspose _

theorem bil_conjTranspose (a : Matrix (Mode Λ) (Mode Λ) ℂ) : (bil a)ᴴ = bil aᴴ := by
  simp only [bil, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, car_cre_conjTranspose,
    conjTranspose_apply]
  exact Finset.sum_comm

/-- The commutator of two elementary bilinear operators. -/
theorem car_hop_commutator (k l m n : Mode Λ) :
    (cre k * ann l) * (cre m * ann n) - (cre m * ann n) * (cre k * ann l) =
      (if l = m then (1 : ℂ) else 0) • (cre k * ann n)
        - (if k = n then (1 : ℂ) else 0) • (cre m * ann l) := by
  have h1 : ann l * cre m = (if l = m then (1 : ℂ) else 0) • (1 : FockOp Λ) - cre m * ann l := by
    rw [eq_sub_iff_add_eq, sec_1_1_car_mixed_proof]
    split_ifs <;> simp
  have h2 : ann n * cre k = (if k = n then (1 : ℂ) else 0) • (1 : FockOp Λ) - cre k * ann n := by
    rw [eq_sub_iff_add_eq, sec_1_1_car_mixed_proof]
    simp only [eq_comm (a := n)]
    split_ifs <;> simp
  have h3 : cre k * cre m = -(cre m * cre k) := eq_neg_of_add_eq_zero_left (car_cre k m)
  have h4 : ann l * ann n = -(ann n * ann l) :=
    eq_neg_of_add_eq_zero_left (sec_1_1_car_ann_proof l n)
  have h5 : (cre k * ann l) * (cre m * ann n) =
      (if l = m then (1 : ℂ) else 0) • (cre k * ann n) - (cre k * cre m) * (ann l * ann n) := by
    rw [show (cre k * ann l) * (cre m * ann n) = cre k * (ann l * cre m) * ann n by
      simp only [mul_assoc], h1]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  have h6 : (cre m * ann n) * (cre k * ann l) =
      (if k = n then (1 : ℂ) else 0) • (cre m * ann l) - (cre m * cre k) * (ann n * ann l) := by
    rw [show (cre m * ann n) * (cre k * ann l) = cre m * (ann n * cre k) * ann l by
      simp only [mul_assoc], h2]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  rw [h5, h6, h3, h4, neg_mul_neg]
  abel

theorem bil_commutator (a b : Matrix (Mode Λ) (Mode Λ) ℂ) :
    bil a * bil b - bil b * bil a = bil (a * b - b * a) := by
  have hab : bil a * bil b =
      ∑ k, ∑ l, ∑ m, ∑ n, (a k l * b m n) • ((cre k * ann l) * (cre m * ann n)) := by
    rw [bil, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [bil, Finset.mul_sum, smul_mul_smul_comm]
  have hba : bil b * bil a =
      ∑ k, ∑ l, ∑ m, ∑ n, (a k l * b m n) • ((cre m * ann n) * (cre k * ann l)) := by
    rw [bil.eq_def a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [bil, Finset.sum_mul, smul_mul_smul_comm, mul_comm (a k l)]
  have h1 : bil (a * b) =
      ∑ k, ∑ l, ∑ m, ∑ n, (a k l * b m n) • (if l = m then (1 : ℂ) else 0) • (cre k * ann n) := by
    simp only [bil, mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [ite_smul, smul_ite]
  have h2 : bil (b * a) =
      ∑ k, ∑ l, ∑ m, ∑ n, (a k l * b m n) • (if k = n then (1 : ℂ) else 0) • (cre m * ann l) := by
    simp only [bil, mul_apply, Finset.sum_smul, ite_smul, smul_ite, one_smul, zero_smul, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm (a k _)]
  rw [sub_eq_add_neg (a * b), ← neg_one_smul ℂ (b * a), bil_add, bil_smul, neg_one_smul,
    ← sub_eq_add_neg, hab, hba, h1, h2]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, car_hop_commutator]

theorem hoppingTerm_eq_bil (τ : Λ → Λ → ℝ) :
    hoppingTerm τ = bil (Matrix.of fun k l => if k.2 = l.2 then -(τ k.1 l.1 : ℂ) else 0) := by
  simp only [hoppingTerm, bil, Fintype.sum_prod_type, of_apply, ite_smul, zero_smul, neg_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem spinOp_eq_bil (x : Λ) (a : Fin 3) :
    spinOp x a = bil (Matrix.of fun k l =>
      if k.1 = x ∧ l.1 = x then (1 / 2 : ℂ) * pauli a k.2 l.2 else 0) := by
  simp only [spinOp, bil, Fintype.sum_prod_type, of_apply, ite_smul, zero_smul, ite_and,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_eq_single x (by intro y _ hy; simp [hy]) (by simp)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single x (by intro y _ hy; simp [hy]) (by simp)]
  simp

theorem siteNum_eq_bil (x : Λ) :
    siteNum x = bil (Matrix.of fun k l => if k.1 = x ∧ l = k then (1 : ℂ) else 0) := by
  simp only [bil, of_apply, ite_smul, zero_smul, one_smul, ite_and]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x (by intro y _ hy; simp [hy]) (by simp)]
  simp [siteNum, modeNum, Fin.sum_univ_two]

theorem car_bil_isHermitian {a : Matrix (Mode Λ) (Mode Λ) ℂ} (ha : a.IsHermitian) :
    (bil a).IsHermitian := by
  rw [IsHermitian, bil_conjTranspose, ha.eq]

theorem hoppingTerm_isHermitian (τ : Λ → Λ → ℝ) (hτ : ∀ x y, τ x y = τ y x) :
    (hoppingTerm τ).IsHermitian := by
  rw [hoppingTerm_eq_bil]
  refine car_bil_isHermitian (IsHermitian.ext fun k l => ?_)
  simp only [of_apply, eq_comm (a := l.2), hτ l.1 k.1]
  split_ifs <;> simp

theorem siteNum_isHermitian (x : Λ) : (siteNum x).IsHermitian := by
  simp only [siteNum, modeNum, cre]
  exact (isHermitian_conjTranspose_mul_self _).add (isHermitian_conjTranspose_mul_self _)

theorem car_pauli_star (a : Fin 3) (σ σ' : Fin 2) : star (pauli a σ' σ) = pauli a σ σ' := by
  fin_cases a <;> fin_cases σ <;> fin_cases σ' <;> simp [pauli]

theorem spinOp_isHermitian (x : Λ) (a : Fin 3) : (spinOp x a).IsHermitian := by
  rw [spinOp_eq_bil]
  refine car_bil_isHermitian (IsHermitian.ext fun k l => ?_)
  simp only [of_apply, and_comm (a := l.1 = x)]
  split_ifs
  · rw [star_mul', car_pauli_star]
    simp
  · simp

theorem defectSum_isHermitian : (defectSum (Λ := Λ)).IsHermitian := by
  have h : ∀ x : Λ, (defect x)ᴴ = defect x := fun x => by
    rw [defect, conjTranspose_pow, conjTranspose_sub, (siteNum_isHermitian x).eq,
      conjTranspose_one]
  rw [IsHermitian, defectSum, conjTranspose_smul, conjTranspose_sum]
  simp [h]

theorem hubbard_isHermitian (τ : Λ → Λ → ℝ) (hτ : ∀ x y, τ x y = τ y x) (u : ℝ) :
    (hubbard τ u).IsHermitian := by
  rw [IsHermitian, hubbard, conjTranspose_add, conjTranspose_smul,
    (hoppingTerm_isHermitian τ hτ).eq, defectSum_isHermitian.eq]
  simp

end ThermalHubbard
