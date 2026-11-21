/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.RegularChartCalculus
import MultilinearRotationalCurvature.CroftonParametric

/-! Tangent projection Jacobians and exact transversality for affine slices. -/
noncomputable section
open Module Set
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

/-- Intrinsic m-dimensional Jacobian of projection to the slice coordinates. -/
def tangentJacobian (F : Space N → Space q) (L : Space N →L[ℝ] Space m) (x : Space N) : ℝ :=
  (L.comp (regularTangent F x).subtypeL).toLinearMap.normDet

theorem normDet_projection_comp (hdim : q+m=N) (F : Space N → Space q)
    (L : Space N →L[ℝ] Space m) (x : Space N) (hx : x ∈ regularZeroSet F)
    (A : Space m →L[ℝ] Space N) (hA : ∀ z, A z ∈ regularTangent F x) :
    (L.comp A).toLinearMap.normDet = tangentJacobian F L x * A.toLinearMap.normDet := by
  let B : Space m →ₗ[ℝ] regularTangent F x := A.toLinearMap.codRestrict _ hA
  let T := (L.comp (regularTangent F x).subtypeL).toLinearMap
  have he : (L.comp A).toLinearMap = T.comp B := rfl
  rw [he, LinearMap.normDet_comp_of_finrank_eq B T (by
    rw [finrank_euclideanSpace_fin, tangent_dimension hdim F x hx])]
  change T.normDet * B.normDet = T.normDet * A.toLinearMap.normDet
  rw [LinearMap.normDet_codRestrict]

/-- The intrinsic Jacobian agrees with the determinant in any orthonormal
tangent frame, as needed for averaging over linear projections. -/
theorem tangentJacobian_eq_frame_abs_det (hdim : q+m=N) (F : Space N → Space q)
    (L : Space N →L[ℝ] Space m) (x : Space N) (hx : x ∈ regularZeroSet F)
    (E : Space m →ₗᵢ[ℝ] Space N) (hE : ∀ z, E z ∈ regularTangent F x) :
    tangentJacobian F L x = |(L.comp E.toContinuousLinearMap).det| := by
  have h := normDet_projection_comp hdim F L x hx E.toContinuousLinearMap hE
  have he : E.toContinuousLinearMap.toLinearMap = E.toLinearMap := by ext z; rfl
  rw [he, E.normDet_eq_one, mul_one, LinearMap.normDet_eq_norm_det] at h
  simpa only [Real.norm_eq_abs] using h.symm

/-- Surjectivity of a pair of equations is precisely surjectivity of the
first equation and of the second equation on the first one's kernel. -/
theorem surjective_prod_iff (A : Space N →L[ℝ] Space q) (L : Space N →L[ℝ] Space m) :
    Function.Surjective (A.prod L) ↔ Function.Surjective A ∧
      Function.Surjective (L.comp A.ker.subtypeL) := by
  constructor
  · intro h
    constructor
    · intro y
      obtain ⟨v,hv⟩ := h (y,0)
      exact ⟨v,congrArg Prod.fst hv⟩
    · intro z
      obtain ⟨v,hv⟩ := h (0,z)
      exact ⟨⟨v,congrArg Prod.fst hv⟩,congrArg Prod.snd hv⟩
  · rintro ⟨hA,hL⟩ ⟨y,z⟩
    obtain ⟨v,hv⟩ := hA y
    obtain ⟨w,hw⟩ := hL (z-L v)
    refine ⟨v+w.1,?_⟩
    apply Prod.ext
    · change A (v+w.1) = y
      have hw0 : A w.1 = 0 := w.2
      rw [map_add,hv,hw0,add_zero]
    · change L (v+w.1) = z
      change L w.1 = z-L v at hw
      rw [map_add,hw]
      abel

theorem slicedSystem_eq (F : Space N → Space q) (L : Space N →L[ℝ] Space m)
    (t : Space m) : slicedSystem F (L,t) =
      fun x => EuclideanSpace.sumEquivProd.symm (F x,L x-t) := by
  funext x
  ext i
  cases i <;> rfl

theorem slicedSystem_derivative (F : Space N → Space q) (hF : ContDiff ℝ 1 F)
    (L : Space N →L[ℝ] Space m) (t : Space m) (x : Space N) :
    fderiv ℝ (slicedSystem F (L,t)) x =
      EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
        ((fderiv ℝ F x).prod L) := by
  rw [slicedSystem_eq]
  exact (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((hF.differentiable (by norm_num) x).hasFDerivAt.prodMk
      (L.hasFDerivAt.sub_const t))).fderiv

theorem slicedSystem_surjective_iff (F : Space N → Space q) (hF : ContDiff ℝ 1 F)
    (L : Space N →L[ℝ] Space m) (t : Space m) (x : Space N) :
    Function.Surjective (fderiv ℝ (slicedSystem F (L,t)) x) ↔
      Function.Surjective (fderiv ℝ F x) ∧
      Function.Surjective (L.comp (regularTangent F x).subtypeL) := by
  rw [slicedSystem_derivative F hF L t x]
  have he : Function.Surjective
      (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp ((fderiv ℝ F x).prod L)) ↔
      Function.Surjective ((fderiv ℝ F x).prod L) := by
    constructor
    · intro h y
      obtain ⟨v,hv⟩ := h (EuclideanSpace.sumEquivProd.symm y)
      exact ⟨v,EuclideanSpace.sumEquivProd.symm.injective hv⟩
    · intro h
      exact EuclideanSpace.sumEquivProd.symm.surjective.comp h
  rw [he, surjective_prod_iff]
  rfl

/-- A regular-level chart identifies its source with the full tangent space. -/
theorem chart_tangent_surjective (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (u : Space m) (hu : u ∈ c.domain) :
    Function.Surjective ((fderiv ℝ c.toFun u).toLinearMap.codRestrict
      (regularTangent F (c.toFun u)) (c.tangent hF u hu)) := by
  have hx : c.toFun u ∈ regularZeroSet F :=
    (c.image_eq ▸ mem_image_of_mem c.toFun hu).1
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin, tangent_dimension hdim F _ hx])).mp
  intro a b hab
  exact c.immersion u hu (congrArg Subtype.val hab)

theorem chart_transverse_iff (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (L : Space N →L[ℝ] Space m)
    (t : Space m) (u : Space m) (hu : u ∈ c.domain) :
    (fderiv ℝ (fun v => L (c.toFun v)) u).det ≠ 0 ↔
      Function.Surjective (fderiv ℝ (slicedSystem F (L,t)) (c.toFun u)) := by
  have hx : c.toFun u ∈ regularZeroSet F :=
    (c.image_eq ▸ mem_image_of_mem c.toFun hu).1
  have hc := (L.hasFDerivAt.comp u (c.differentiableAt u hu).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => L (c.toFun v)) u = _ at hc
  rw [hc, det_ne_zero_iff_injective]
  change Function.Injective (L.comp (fderiv ℝ c.toFun u)).toLinearMap ↔ _
  rw [LinearMap.injective_iff_surjective]
  change Function.Surjective (L.comp (fderiv ℝ c.toFun u)) ↔ _
  rw [slicedSystem_surjective_iff F hF L t, and_iff_right hx.2]
  let B := (fderiv ℝ c.toFun u).toLinearMap.codRestrict
    (regularTangent F (c.toFun u)) (c.tangent hF u hu)
  have hB : Function.Surjective B := chart_tangent_surjective hdim F hF c u hu
  constructor
  · intro h z
    obtain ⟨v,hv⟩ := h z
    exact ⟨B v,hv⟩
  · intro h z
    obtain ⟨v,hv⟩ := h z
    obtain ⟨w,hw⟩ := hB v
    exact ⟨w,by change L ((B w).1) = z; rw [hw]; exact hv⟩

end MultilinearRotationalCurvature.Crofton
