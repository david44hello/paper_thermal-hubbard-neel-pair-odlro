-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalHubbard.Defs.Measurement

/-!
# The first and second moments of the uniform measure on the sphere

A linear isometry of the space preserves the uniform measure on the sphere. The moments follow from
this invariance for the sign change of one coordinate and for the permutations of the coordinates.
-/

@[expose] public section

namespace ThermalHubbard

open MeasureTheory
open scoped Pointwise

instance sphereProb_isProbabilityMeasure : IsProbabilityMeasure sphereProb := by
  constructor
  rw [sphereProb, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

/-- The map of the sphere to itself that a linear isometry of the space induces. -/
def sph_map (f : Space ≃ₗᵢ[ℝ] Space) (n : Sphere) : Sphere :=
  ⟨f n, by simp⟩

theorem sph_map_continuous (f : Space ≃ₗᵢ[ℝ] Space) : Continuous (sph_map f) :=
  (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- The cone over a preimage is the preimage of the cone. -/
theorem sph_cone_preimage (f : Space ≃ₗᵢ[ℝ] Space) (s : Set Sphere) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sph_map f ⁻¹' s) : Set Space) =
      f ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set Space)) := by
  ext v
  simp only [Set.mem_smul, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sph_map f n, hn, rfl⟩, (f.map_smul r (n : Space)).symm⟩
  · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, hv⟩
    refine ⟨r, hr, _, ⟨sph_map f.symm n, ?_, rfl⟩, ?_⟩
    · have h : sph_map f (sph_map f.symm n) = n := Subtype.ext (f.apply_symm_apply _)
      rw [Set.mem_preimage, h]
      exact hn
    · apply f.injective
      rw [← hv, f.map_smul]
      exact congrArg _ (f.apply_symm_apply _)

/-- A linear isometry preserves the surface measure of the sphere. -/
theorem sph_map_toSphere (f : Space ≃ₗᵢ[ℝ] Space) :
    (volume : Measure Space).toSphere.map (sph_map f) = (volume : Measure Space).toSphere := by
  ext s hs
  have hm := (sph_map_continuous f).measurable
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    sph_cone_preimage]
  congr 1
  exact f.measurePreserving.measure_preimage_equiv (f := f.toMeasurableEquiv) _

/-- A linear isometry preserves the uniform probability measure on the sphere. -/
theorem sph_map_sphereProb (f : Space ≃ₗᵢ[ℝ] Space) :
    sphereProb.map (sph_map f) = sphereProb := by
  rw [sphereProb, Measure.map_smul, sph_map_toSphere]
  exact (sph_map_continuous f).aemeasurable

theorem sph_integral_comp (f : Space ≃ₗᵢ[ℝ] Space) (F : Sphere → ℝ) (hF : Continuous F) :
    ∫ n, F (sph_map f n) ∂sphereProb = ∫ n, F n ∂sphereProb := by
  conv_rhs => rw [← sph_map_sphereProb f]
  exact (integral_map (sph_map_continuous f).aemeasurable hF.aestronglyMeasurable).symm

theorem sph_coord_continuous (a : Fin 3) : Continuous fun n : Sphere => (n : Space) a :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val

theorem sph_coord_mul_continuous (a b : Fin 3) :
    Continuous fun n : Sphere => (n : Space) a * (n : Space) b :=
  (sph_coord_continuous a).mul (sph_coord_continuous b)

/-- The linear isometry that changes the sign of the coordinate `a`. -/
noncomputable def sph_flip (a : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun b =>
    if b = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem sph_flip_same (a : Fin 3) (n : Sphere) :
    (sph_map (sph_flip a) n : Space) a = -(n : Space) a := by
  simp [sph_map, sph_flip]

theorem sph_flip_ne {a b : Fin 3} (h : b ≠ a) (n : Sphere) :
    (sph_map (sph_flip a) n : Space) b = (n : Space) b := by
  simp [sph_map, sph_flip, h]

theorem sphere_first_moment (a : Fin 3) : ∫ n, (n : Space) a ∂sphereProb = 0 := by
  have h := sph_integral_comp (sph_flip a) _ (sph_coord_continuous a)
  simp only [sph_flip_same, integral_neg] at h
  linarith

theorem sph_mixed_moment {a b : Fin 3} (h : a ≠ b) :
    ∫ n, (n : Space) a * (n : Space) b ∂sphereProb = 0 := by
  have h' := sph_integral_comp (sph_flip a) _ (sph_coord_mul_continuous a b)
  simp only [sph_flip_same, sph_flip_ne h.symm, neg_mul, integral_neg] at h'
  linarith

theorem sph_diagonal_moment_eq (a b : Fin 3) :
    ∫ n, (n : Space) a * (n : Space) a ∂sphereProb =
      ∫ n, (n : Space) b * (n : Space) b ∂sphereProb := by
  have h := sph_integral_comp (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)) _
    (sph_coord_mul_continuous b b)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp [sph_map, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

theorem sph_sum_sq (n : Sphere) : ∑ a : Fin 3, (n : Space) a * (n : Space) a = 1 := by
  have h : ‖(n : Space)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere n, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa only [pow_two] using h

theorem sph_sum_diagonal_moment :
    ∑ a : Fin 3, ∫ n, (n : Space) a * (n : Space) a ∂sphereProb = 1 := by
  rw [← integral_finsetSum _ fun a _ =>
    (sph_coord_mul_continuous a a).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp [sph_sum_sq]

theorem sphere_second_moment (a b : Fin 3) :
    ∫ n, (n : Space) a * (n : Space) b ∂sphereProb = if a = b then 1 / 3 else 0 := by
  split_ifs with h
  · subst h
    have hs := sph_sum_diagonal_moment
    rw [Finset.sum_congr rfl fun b _ => sph_diagonal_moment_eq b a] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  · exact sph_mixed_moment h

end ThermalHubbard
