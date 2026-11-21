/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonChartMeasurable

/-! Averaging the projection formula in Euclidean chart coordinates. -/
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal ContDiff
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

def chartJacobian {F : Space N → Space q} (c : RegularChart F m)
    (p : MatrixCoordinates N m × Space m) : ℝ≥0∞ :=
  ENNReal.ofReal |((matrixMap N m p.1).comp (fderiv ℝ c.toFun p.2)).det|

theorem measurable_chartJacobian {F : Space N → Space q} (c : RegularChart F m) :
    Measurable (chartJacobian c) := by
  have hc : Continuous (fun p : (Space N →L[ℝ] Space m) × (Space m →L[ℝ] Space N) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (hc.measurable.comp
      (((matrixMap N m).measurable.comp measurable_fst).prodMk
        ((measurable_fderiv ℝ c.toFun).comp measurable_snd)))))

theorem chart_full_offset_average (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (s : Set (Space N))
    (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet F ∩ c.ambient)
    (κ : ℝ) (havg : ∀ x ∈ regularZeroSet F,
      (∫⁻ A, ENNReal.ofReal (tangentJacobian F (matrixMap N m A) x)
        ∂ballProbability (Fin m × Fin N)) = ENNReal.ofReal κ) :
    (∫⁻ A : MatrixCoordinates N m, ∫⁻ t, surfaceFiberCount F (matrixMap N m A) s t
      ∂(volume : Measure (Space m)) ∂ballProbability (Fin m × Fin N)) =
      ENNReal.ofReal κ * Measure.euclideanHausdorffMeasure m s := by
  let B := c.domain ∩ c.toFun ⁻¹' s
  have hB : MeasurableSet B := measurable_inter_preimage c.domain c.domain_open.measurableSet
    c.toFun c.smooth.continuousOn s hs
  have him : c.toFun '' B = s := chart_domain_image F c s hsub
  have hproj (A : MatrixCoordinates N m) : ContDiffOn ℝ 1
      (fun u => matrixMap N m A (c.toFun u)) c.domain :=
    (matrixMap N m A).contDiff.comp_contDiffOn c.smooth
  have hfixed (A : MatrixCoordinates N m) :
      (∫⁻ t, surfaceFiberCount F (matrixMap N m A) s t) =
        ∫⁻ u in B, chartJacobian c (A,u) := by
    have he : surfaceFiberCount F (matrixMap N m A) s =
        regularFiberCount (fun u => matrixMap N m A (c.toFun u)) B := by
      funext t
      rw [← him]
      exact chart_surfaceFiberCount hdim F hF c _ B inter_subset_left t
    rw [he,← lintegral_abs_det_eq_lintegral_regularFiberCount_on_open _ c.domain c.domain_open
      (hproj A) B hB inter_subset_left volume]
    apply setLIntegral_congr_fun hB
    intro u hu
    have hd := ((matrixMap N m A).hasFDerivAt.comp u (c.differentiableAt u hu.1).hasFDerivAt).fderiv
    change fderiv ℝ (fun u => matrixMap N m A (c.toFun u)) u = _ at hd
    change ENNReal.ofReal |(fderiv ℝ (fun v => matrixMap N m A (c.toFun v)) u).det| = _
    rw [hd]
    rfl
  have hinner (u : Space m) (hu : u ∈ B) :
      (∫⁻ A, chartJacobian c (A,u) ∂ballProbability (Fin m × Fin N)) =
        ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet := by
    have hx : c.toFun u ∈ regularZeroSet F := (hsub hu.2).1
    have ht : Measurable (fun A : MatrixCoordinates N m =>
        ENNReal.ofReal (tangentJacobian F (matrixMap N m A) (c.toFun u))) := by
      exact ENNReal.measurable_ofReal.comp (AreaFormula.continuous_normDet.measurable.comp
        (((matrixMap N m).continuous.clm_comp continuous_const).measurable))
    have he (A : MatrixCoordinates N m) : chartJacobian c (A,u) =
        ENNReal.ofReal (tangentJacobian F (matrixMap N m A) (c.toFun u)) *
          ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet := by
      unfold chartJacobian
      have hd := normDet_projection_comp hdim F (matrixMap N m A) _ hx _ (c.tangent hF u hu.1)
      rw [LinearMap.normDet_eq_norm_det,Real.norm_eq_abs] at hd
      rw [hd,ENNReal.ofReal_mul (show 0 ≤ tangentJacobian F (matrixMap N m A) (c.toFun u)
        from LinearMap.normDet_nonneg _)]
    simp_rw [he]
    rw [lintegral_mul_const _ ht,havg _ hx]
  have hJ : Measurable (fun u : Space m =>
      ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet) :=
    ENNReal.measurable_ofReal.comp (AreaFormula.continuous_normDet.measurable.comp
      (measurable_fderiv ℝ c.toFun))
  have harea : Measure.euclideanHausdorffMeasure m s =
      ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet := by
    have hh := AreaFormula.lintegral_image_fderiv hB
      (fun u hu => c.differentiableAt u hu.1) (c.injOn.mono inter_subset_left) (fun _ => 1)
    simpa only [him,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,one_mul,mul_one] using hh
  calc
    _ = ∫⁻ A : MatrixCoordinates N m, ∫⁻ u in B, chartJacobian c (A,u)
        ∂(volume : Measure (Space m)) ∂ballProbability (Fin m × Fin N) :=
      lintegral_congr hfixed
    _ = ∫⁻ u in B, ∫⁻ A, chartJacobian c (A,u) ∂ballProbability (Fin m × Fin N) :=
      lintegral_lintegral_swap (measurable_chartJacobian c).aemeasurable
    _ = ∫⁻ u in B, ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet :=
      setLIntegral_congr_fun hB hinner
    _ = _ := by rw [lintegral_const_mul _ hJ,harea]

end MultilinearRotationalCurvature.Crofton
