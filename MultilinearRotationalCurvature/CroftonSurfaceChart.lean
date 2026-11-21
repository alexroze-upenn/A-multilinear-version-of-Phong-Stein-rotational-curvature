/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonTangent
import MultilinearRotationalCurvature.CroftonRegularArea

/-! The projection counting formula on a single regular-level chart. -/
noncomputable section
open Module MeasureTheory Set
open scoped ENNReal ContDiff
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

def surfaceFiber (F : Space N → Space q) (L : Space N →L[ℝ] Space m)
    (s : Set (Space N)) (t : Space m) : Set (Space N) :=
  {x | x ∈ s ∧ L x = t ∧ Function.Surjective (fderiv ℝ (slicedSystem F (L,t)) x)}

def surfaceFiberCount (F : Space N → Space q) (L : Space N →L[ℝ] Space m)
    (s : Set (Space N)) (t : Space m) : ℝ≥0∞ := (surfaceFiber F L s t).encard.toENNReal

theorem chart_projection_jacobian (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (L : Space N →L[ℝ] Space m)
    (u : Space m) (hu : u ∈ c.domain) :
    |(fderiv ℝ (fun v => L (c.toFun v)) u).det| =
      tangentJacobian F L (c.toFun u) * (fderiv ℝ c.toFun u).toLinearMap.normDet := by
  have hx : c.toFun u ∈ regularZeroSet F :=
    (c.image_eq ▸ mem_image_of_mem c.toFun hu).1
  have hc := (L.hasFDerivAt.comp u (c.differentiableAt u hu).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => L (c.toFun v)) u = _ at hc
  rw [hc]
  simpa only [LinearMap.normDet_eq_norm_det,Real.norm_eq_abs] using
    normDet_projection_comp hdim F L (c.toFun u) hx _ (c.tangent hF u hu)

theorem chart_surfaceFiberCount (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (L : Space N →L[ℝ] Space m)
    (s : Set (Space m)) (hsub : s ⊆ c.domain) (t : Space m) :
    surfaceFiberCount F L (c.toFun '' s) t =
      regularFiberCount (fun v => L (c.toFun v)) s t := by
  let A := {u | u ∈ s ∩ regularPoints (fun v => L (c.toFun v)) ∧ L (c.toFun u) = t}
  have hi : InjOn c.toFun A := c.injOn.mono (fun _ hu => hsub hu.1.1)
  have he : c.toFun '' A = surfaceFiber F L (c.toFun '' s) t := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu.1.1,rfl⟩,hu.2,
        (chart_transverse_iff hdim F hF c L t u (hsub hu.1.1)).mp hu.1.2⟩
    · rintro ⟨⟨u,hu,rfl⟩,hLt,hr⟩
      exact ⟨u,⟨⟨hu,(chart_transverse_iff hdim F hF c L t u (hsub hu)).mpr hr⟩,hLt⟩,rfl⟩
  have hc := hi.encard_image
  rw [he] at hc
  exact congrArg ENat.toENNReal hc

theorem chart_domain_image (F : Space N → Space q) (c : RegularChart F m)
    (s : Set (Space N)) (hsub : s ⊆ regularZeroSet F ∩ c.ambient) :
    c.toFun '' (c.domain ∩ c.toFun ⁻¹' s) = s := by
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩; exact hu.2
  · intro x hx
    have hi : x ∈ c.toFun '' c.domain := c.image_eq ▸ hsub hx
    obtain ⟨u,hu,rfl⟩ := hi
    exact ⟨u,⟨hu,hx⟩,rfl⟩

/-- The manifold projection formula and Borel measurability on any Borel
subset of a single chart. Neither side is required to be finite. -/
theorem chart_projection_area (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (L : Space N →L[ℝ] Space m)
    (s : Set (Space N)) (hs : MeasurableSet s)
    (hsub : s ⊆ regularZeroSet F ∩ c.ambient) :
    Measurable (surfaceFiberCount F L s) ∧
    (∫⁻ x in s, ENNReal.ofReal (tangentJacobian F L x)
      ∂Measure.euclideanHausdorffMeasure m) = ∫⁻ t, surfaceFiberCount F L s t := by
  let B := c.domain ∩ c.toFun ⁻¹' s
  have hB : MeasurableSet B := measurable_inter_preimage c.domain c.domain_open.measurableSet
    c.toFun c.smooth.continuousOn s hs
  have himage : c.toFun '' B = s := chart_domain_image F c s hsub
  have hproj : ContDiffOn ℝ 1 (fun v => L (c.toFun v)) c.domain :=
    L.contDiff.comp_contDiffOn c.smooth
  have hcount : surfaceFiberCount F L s = regularFiberCount (fun v => L (c.toFun v)) B := by
    funext t
    rw [← himage]
    exact chart_surfaceFiberCount hdim F hF c L B inter_subset_left t
  refine ⟨?_,?_⟩
  · rw [hcount]
    exact measurable_regularFiberCount_on_open _ c.domain c.domain_open hproj B hB inter_subset_left
  · calc
      _ = ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet *
          ENNReal.ofReal (tangentJacobian F L (c.toFun u)) := by
        rw [← himage]
        exact AreaFormula.lintegral_image_fderiv hB
          (fun u hu => c.differentiableAt u hu.1) (c.injOn.mono inter_subset_left) _
      _ = ∫⁻ u in B, ENNReal.ofReal |(fderiv ℝ (fun v => L (c.toFun v)) u).det| := by
        apply setLIntegral_congr_fun hB
        intro u hu
        change ENNReal.ofReal (fderiv ℝ c.toFun u).toLinearMap.normDet *
          ENNReal.ofReal (tangentJacobian F L (c.toFun u)) =
          ENNReal.ofReal |(fderiv ℝ (fun v => L (c.toFun v)) u).det|
        rw [chart_projection_jacobian hdim F hF c L u hu.1,
          ENNReal.ofReal_mul (show 0 ≤ tangentJacobian F L (c.toFun u) from LinearMap.normDet_nonneg _)]
        exact mul_comm _ _
      _ = ∫⁻ t, regularFiberCount (fun v => L (c.toFun v)) B t :=
        lintegral_abs_det_eq_lintegral_regularFiberCount_on_open _ c.domain c.domain_open hproj
          B hB inter_subset_left volume
      _ = _ := by rw [hcount]

end MultilinearRotationalCurvature.Crofton
