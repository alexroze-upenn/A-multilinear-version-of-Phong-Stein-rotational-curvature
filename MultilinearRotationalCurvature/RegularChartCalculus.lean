/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.RegularLevelCharts

/-! Pure calculus of regular-level charts. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace MultilinearRotationalCurvature.ManifoldGraph
variable {N q m : ℕ}
theorem RegularChart.differentiableAt {P : Space N → Space q}
    (c : RegularChart P m) (u : Space m) (hu : u ∈ c.domain) :
    DifferentiableAt ℝ c.toFun u :=
  ((c.smooth u hu).differentiableWithinAt (by norm_num)).differentiableAt
    (c.domain_open.mem_nhds hu)

theorem RegularChart.tangent {P : Space N → Space q} (hP : ContDiff ℝ 1 P)
    (c : RegularChart P m) (u : Space m) (hu : u ∈ c.domain) (z : Space m) :
    (fderiv ℝ c.toFun u) z ∈ regularTangent P (c.toFun u) := by
  have hz : (fun v => P (c.toFun v)) =ᶠ[𝓝 u] (fun _ => (0:Space q)) := by
    filter_upwards [c.domain_open.mem_nhds hu] with v hv
    exact ((c.image_eq ▸ mem_image_of_mem c.toFun hv) :
      c.toFun v ∈ regularZeroSet P ∩ c.ambient).1.1
  have he := hz.fderiv_eq (𝕜 := ℝ)
  have hc := ((hP.differentiable (by norm_num) (c.toFun u)).hasFDerivAt.comp u
    (c.differentiableAt u hu).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => P (c.toFun v)) u = _ at hc
  have hzero : fderiv ℝ (fun _ : Space m => (0:Space q)) u = 0 :=
    (hasFDerivAt_const (0:Space q) u).fderiv
  rw [hc,hzero] at he
  change (fderiv ℝ P (c.toFun u)) ((fderiv ℝ c.toFun u) z) = 0
  exact congrArg (fun L : Space m →L[ℝ] Space q => L z) he

theorem measurable_inter_preimage {a b : ℕ} (s : Set (Space a)) (hs : MeasurableSet s)
    (f : Space a → Space b) (hf : ContinuousOn f s) (t : Set (Space b)) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  classical
  let g := s.piecewise f 0
  have hg : Measurable g := hf.measurable_piecewise continuous_zero.continuousOn hs
  convert hs.inter (hg ht) using 1
  ext x
  by_cases hx : x ∈ s <;> simp [g,hx]

end MultilinearRotationalCurvature.ManifoldGraph
