/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaAssembly

/-! Weighted rectangular area formula, derived from the proved set formula.
The measure transport argument adapts Mathlib's Jacobian.lean proof
(S. Gouëzel, Apache 2.0) to Hausdorff target measure. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace MultilinearRotationalCurvature.AreaFormula
variable {r N : ℕ} {s : Set (Euclidean r)} {f : Euclidean r → Euclidean N}
  {f' : Euclidean r → Euclidean r →L[ℝ] Euclidean N}

/-- Area formula with a specified derivative within the integration set. -/
theorem area_within (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    euclideanHausdorffMeasure r (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet :=
  le_antisymm (area_image_le_lintegral hs hf') (area_lintegral_le_image hs hf' hf)

theorem measurableEmbedding_within (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    MeasurableEmbedding (s.domRestrict f) :=
  (show DifferentiableOn ℝ f s from fun x hx => (hf' x hx).differentiableWithinAt).continuousOn.measurableEmbedding hs hf

theorem map_withDensity_normDet (hs : MeasurableSet s) (hfm : Measurable f)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    Measure.map f (((volume : Measure (Euclidean r)).restrict s).withDensity
      (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet)) =
      (euclideanHausdorffMeasure r).restrict (f '' s) := by
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hfm ht,withDensity_apply _ (hfm ht),
    Measure.restrict_apply ht,Measure.restrict_restrict (hfm ht)]
  rw [← area_within ((hfm ht).inter hs)
    (fun x hx => (hf' x hx.2).mono inter_subset_right) (hf.mono inter_subset_right)]
  rw [image_preimage_inter]

theorem restrict_map_withDensity_normDet (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    Measure.map (s.domRestrict f) (comap (↑)
      ((volume : Measure (Euclidean r)).withDensity
        (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet))) =
      (euclideanHausdorffMeasure r).restrict (f '' s) := by
  obtain ⟨u,hu,uf⟩ : ∃ u, Measurable u ∧ EqOn u f s := by
    classical
    refine ⟨piecewise s f 0,?_,piecewise_eqOn _ _ _⟩
    refine ContinuousOn.measurable_piecewise ?_ continuous_zero.continuousOn hs
    exact (show DifferentiableOn ℝ f s from fun x hx => (hf' x hx).differentiableWithinAt).continuousOn
  have hu' : ∀ x ∈ s, HasFDerivWithinAt u (f' x) s x := fun x hx =>
    (hf' x hx).congr (fun y hy => uf hy) (uf hx)
  set F : s → Euclidean N := u ∘ (↑) with hF
  have hmap : Measure.map F (comap (↑)
      ((volume : Measure (Euclidean r)).withDensity
        (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet))) =
      (euclideanHausdorffMeasure r).restrict (u '' s) := by
    rw [hF,← Measure.map_map hu measurable_subtype_coe,map_comap_subtype_coe hs,
      restrict_withDensity hs]
    exact map_withDensity_normDet hs hu hu' (hf.congr uf.symm)
  rw [uf.image_eq] at hmap
  have he : F = s.domRestrict f := by
    funext x
    exact uf x.2
  rwa [he] at hmap

/-- Weighted area formula; the weight need not be measurable. -/
theorem lintegral_image_normDet (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s)
    (hJ : AEMeasurable (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet)
      ((volume : Measure (Euclidean r)).restrict s)) (g : Euclidean N → ℝ≥0∞) :
    (∫⁻ y in f '' s, g y ∂euclideanHausdorffMeasure r) =
      ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet * g (f x) := by
  rw [← restrict_map_withDensity_normDet hs hf',
    (measurableEmbedding_within hs hf' hf).lintegral_map]
  simp only [Set.domRestrict_apply,← Function.comp_apply (f := g)]
  rw [← (MeasurableEmbedding.subtype_coe hs).lintegral_map,map_comap_subtype_coe hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ _ _ hs]
  · simp only [Pi.mul_apply]
  · simp only [eventually_true,ENNReal.ofReal_lt_top]
  · exact hJ
  · exact hf

theorem lintegral_image_fderiv (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, DifferentiableAt ℝ f x) (hf : InjOn f s)
    (g : Euclidean N → ℝ≥0∞) :
    (∫⁻ y in f '' s, g y ∂euclideanHausdorffMeasure r) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet * g (f x) := by
  apply lintegral_image_normDet hs (fun x hx => (hf' x hx).hasFDerivAt.hasFDerivWithinAt) hf
  exact (ENNReal.measurable_ofReal.comp
    (continuous_normDet.measurable.comp (measurable_fderiv ℝ f))).aemeasurable

end MultilinearRotationalCurvature.AreaFormula
