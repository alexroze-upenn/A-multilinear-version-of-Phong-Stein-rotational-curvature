/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonSurfaceChart
import MultilinearRotationalCurvature.CroftonAveraging

/-! Joint measurability of transverse counts in open manifold charts. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

def chartFamily {F : Space N → Space q} (c : RegularChart F m)
    (p : MatrixCoordinates N m × Space m) : Space m := matrixMap N m p.1 (c.toFun p.2)

theorem chartFamily_contDiffOn {F : Space N → Space q} (c : RegularChart F m) :
    ContDiffOn ℝ 1 (chartFamily c) (Prod.snd ⁻¹' c.domain) := by
  have h1 : ContDiffOn ℝ 1 (fun p : MatrixCoordinates N m × Space m => matrixMap N m p.1)
      (Prod.snd ⁻¹' c.domain) := ((matrixMap N m).contDiff.comp contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun p : MatrixCoordinates N m × Space m => c.toFun p.2)
      (Prod.snd ⁻¹' c.domain) := c.smooth.comp contDiff_snd.contDiffOn (fun _ hx => hx)
  exact h1.clm_apply h2

theorem measurable_chart_matrix_count (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (s : Set (Space N))
    (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet F ∩ c.ambient) :
    Measurable (fun p : MatrixCoordinates N m × Space m => surfaceFiberCount F (matrixMap N m p.1) s p.2) := by
  let B := c.domain ∩ c.toFun ⁻¹' s
  have hB : MeasurableSet B := measurable_inter_preimage c.domain c.domain_open.measurableSet
    c.toFun c.smooth.continuousOn s hs
  have him : c.toFun '' B = s := chart_domain_image F c s hsub
  have hm := measurable_parameterFiberCount_on_open (chartFamily c)
    (Prod.snd ⁻¹' c.domain) (c.domain_open.preimage continuous_snd)
    (chartFamily_contDiffOn c) (Prod.snd ⁻¹' B) (hB.preimage measurable_snd)
    (fun p hp => hp.1)
  have he : (fun p : MatrixCoordinates N m × Space m => surfaceFiberCount F (matrixMap N m p.1) s p.2) =
      parameterFiberCount (chartFamily c) (Prod.snd ⁻¹' B) := by
    funext p
    rw [← him,chart_surfaceFiberCount hdim F hF c _ B inter_subset_left]
    unfold regularFiberCount fiberCount parameterFiberCount
    congr 2
    ext u
    simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,chartFamily,and_assoc]
  rwa [he]

theorem measurable_chart_surface_count (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (s : Set (Space N))
    (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet F ∩ c.ambient) :
    Measurable (fun p : CroftonParameters N m => surfaceFiberCount F p.1 s p.2) := by
  have hi : Continuous (fun p : CroftonParameters N m => (operatorCoordinates N m p.1,p.2)) :=
    ((operatorCoordinates N m).toContinuousLinearMap.continuous.comp continuous_fst).prodMk continuous_snd
  have hm := (measurable_chart_matrix_count hdim F hF c s hs hsub).comp hi.measurable
  change Measurable (fun p : CroftonParameters N m =>
    surfaceFiberCount F (matrixMap N m (operatorCoordinates N m p.1)) s p.2) at hm
  simpa only [matrixMap_operatorCoordinates] using hm

end MultilinearRotationalCurvature.Crofton
