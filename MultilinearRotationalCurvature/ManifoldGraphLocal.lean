/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphTangent
import MultilinearRotationalCurvature.AreaFormulaWeighted

/-! Graph Jacobian factorization and chartwise surface area. -/
noncomputable section
open Module MeasureTheory Set
open scoped ENNReal ContDiff Pointwise
namespace MultilinearRotationalCurvature
namespace ManifoldGraph

variable {N q m n : ℕ}

def graphMap (G : Space N → Space n) (x : Space N) : Space (N+n) := graphPair x (G x)

def graphDerivative (G : Space N → Space n) (x : Space N) : Space N →L[ℝ] Space (N+n) :=
  graphInl N n + (graphInr N n).comp (fderiv ℝ G x)

theorem graphMap_injective (G : Space N → Space n) : Function.Injective (graphMap G) := by
  intro x y h
  have hh := congrArg (graphX N n) h
  simpa only [graphMap,graphX_pair] using hh

theorem graphMap_hasFDerivAt (G : Space N → Space n) (x : Space N)
    (hG : DifferentiableAt ℝ G x) : HasFDerivAt (graphMap G) (graphDerivative G x) x := by
  have he : graphMap G = fun z => graphInl N n z + graphInr N n (G z) := by
    funext z
    change graphPair z (G z) = graphPair z 0 + graphPair 0 (G z)
    rw [← graphPair_add,add_zero,zero_add]
  rw [he]
  exact (graphInl N n).hasFDerivAt.add
    ((graphInr N n).hasFDerivAt.comp x hG.hasFDerivAt)

/-- Composition of the graph differential with any tangent parametrization. -/
theorem normDet_graph_comp (hdim : q+m=N) (P : Space N → Space q)
    (G : Space N → Space n) (x : Space N) (hx : x ∈ regularZeroSet P)
    (A : Space m →L[ℝ] Space N) (hA : ∀ z, A z ∈ regularTangent P x) :
    ((graphDerivative G x).comp A).toLinearMap.normDet =
      graphTangentJacobian P G x * A.toLinearMap.normDet := by
  let B : Space m →ₗ[ℝ] regularTangent P x := A.toLinearMap.codRestrict _ hA
  let L := graphLinear (regularTangent P x).subtypeₗᵢ
    ((fderiv ℝ G x).comp (regularTangent P x).subtypeL)
  have he : ((graphDerivative G x).comp A).toLinearMap = L.comp B := by
    apply LinearMap.ext
    intro z
    change graphPair (A z) 0 + graphPair 0 ((fderiv ℝ G x) (A z)) = _
    rw [← graphPair_add,add_zero,zero_add]
    rfl
  rw [he,LinearMap.normDet_comp_of_finrank_eq B L (by
    rw [finrank_euclideanSpace_fin,tangent_dimension hdim P x hx])]
  change L.normDet * B.normDet = L.normDet * A.toLinearMap.normDet
  rw [LinearMap.normDet_codRestrict]

/-- Chartwise area formula. The chart derivative need only be tangent;
its injectivity is required on the integration set, not on the derivative. -/
theorem chart_graph_area (hdim : q+m=N) (P : Space N → Space q)
    (G : Space N → Space n) (φ : Space m → Space N) (s : Set (Space m))
    (hs : MeasurableSet s) (hφ : ∀ u ∈ s, DifferentiableAt ℝ φ u) (hinj : InjOn φ s)
    (hreg : ∀ u ∈ s, φ u ∈ regularZeroSet P)
    (hG : ∀ u ∈ s, DifferentiableAt ℝ G (φ u))
    (htan : ∀ u ∈ s, ∀ z, (fderiv ℝ φ u) z ∈ regularTangent P (φ u)) :
    (∫⁻ x in φ '' s, ENNReal.ofReal (graphTangentJacobian P G x)
      ∂Measure.euclideanHausdorffMeasure m) =
      Measure.euclideanHausdorffMeasure m (graphMap G '' (φ '' s)) := by
  rw [AreaFormula.lintegral_image_fderiv hs hφ hinj]
  have hc (u : Space m) (hu : u ∈ s) :
      HasFDerivWithinAt (fun v => graphMap G (φ v))
        ((graphDerivative G (φ u)).comp (fderiv ℝ φ u)) s u :=
    ((graphMap_hasFDerivAt G (φ u) (hG u hu)).comp u (hφ u hu).hasFDerivAt).hasFDerivWithinAt
  have hi : InjOn (fun v => graphMap G (φ v)) s := (graphMap_injective G).injOn.comp hinj (mapsTo_image φ s)
  rw [image_image]
  rw [AreaFormula.area_within hs hc hi]
  apply setLIntegral_congr_fun hs
  intro u hu
  change ENNReal.ofReal (fderiv ℝ φ u).toLinearMap.normDet *
    ENNReal.ofReal (graphTangentJacobian P G (φ u)) =
    ENNReal.ofReal ((graphDerivative G (φ u)).comp (fderiv ℝ φ u)).toLinearMap.normDet
  rw [normDet_graph_comp hdim P G (φ u) (hreg u hu) _ (htan u hu),
    ENNReal.ofReal_mul (show 0 ≤ graphTangentJacobian P G (φ u) from LinearMap.normDet_nonneg _)]
  exact mul_comm _ _

/-- Recover the unscaled graph area from the half-scaled graph. -/
theorem scaled_graph_area (G : Space N → Space n) (s : Set (Space N)) :
    ENNReal.ofReal ((2:ℝ)^m) * Measure.euclideanHausdorffMeasure m (scaledGraph G '' s) =
      Measure.euclideanHausdorffMeasure m (graphMap G '' s) := by
  have he : scaledGraph G '' s = (1/2:ℝ) • (graphMap G '' s) := by
    change (fun x => (1/2:ℝ) • graphMap G x) '' s = _
    change (fun x => (1/2:ℝ) • graphMap G x) '' s =
      (fun y => (1/2:ℝ) • y) '' (graphMap G '' s)
    rw [Set.image_image]
  rw [he,Measure.euclideanHausdorffMeasure_smul₀ m (by norm_num : (1/2:ℝ) ≠ 0)]
  have hc : ENNReal.ofReal ((2:ℝ)^m) * (‖(1/2:ℝ)‖₊ ^ m : ℝ≥0∞) = 1 := by
    simp only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
    rw [← mul_pow]
    norm_num
    rw [ENNReal.mul_inv_cancel (by norm_num) (by simp),one_pow]
  change ENNReal.ofReal ((2:ℝ)^m) * ((‖(1/2:ℝ)‖₊ ^ m : ℝ≥0∞) * _) = _
  rw [← mul_assoc,hc,one_mul]

end ManifoldGraph
end MultilinearRotationalCurvature
