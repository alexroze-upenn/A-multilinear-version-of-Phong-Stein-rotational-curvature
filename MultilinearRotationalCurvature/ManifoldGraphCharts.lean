/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.RegularChartCalculus
import MultilinearRotationalCurvature.ManifoldGraphLocal

/-! Tangency of regular-level charts and graph area on their Borel subsets. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace MultilinearRotationalCurvature
namespace ManifoldGraph
variable {N q m n : ℕ}

/-- Graph area on any Borel subset lying in a single regular-level chart. -/
theorem RegularChart.graph_area (hdim : q+m=N) {P : Space N → Space q}
    (hP : ContDiff ℝ 1 P) (c : RegularChart P m) (G : Space N → Space n)
    (t : Set (Space N)) (ht : MeasurableSet t)
    (hsub : t ⊆ regularZeroSet P ∩ c.ambient)
    (hG : ∀ x ∈ t, DifferentiableAt ℝ G x) :
    (∫⁻ x in t, ENNReal.ofReal (graphTangentJacobian P G x)
      ∂Measure.euclideanHausdorffMeasure m) =
      Measure.euclideanHausdorffMeasure m (graphMap G '' t) := by
  let s := c.domain ∩ c.toFun ⁻¹' t
  have hs : MeasurableSet s := measurable_inter_preimage c.domain c.domain_open.measurableSet
    c.toFun c.smooth.continuousOn t ht
  have himage : c.toFun '' s = t := by
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact hu.2
    · intro x hx
      have hi : x ∈ c.toFun '' c.domain := c.image_eq ▸ hsub hx
      obtain ⟨u,hu,rfl⟩ := hi
      exact ⟨u,⟨hu,hx⟩,rfl⟩
  have hh := chart_graph_area hdim P G c.toFun s hs
    (fun u hu => c.differentiableAt u hu.1) (c.injOn.mono inter_subset_left)
    (fun u hu => (hsub hu.2).1) (fun u hu => hG _ hu.2)
    (fun u hu => c.tangent hP u hu.1)
  simpa only [himage] using hh

theorem graphMap_continuousOn (G : Space N → Space n) (s : Set (Space N))
    (hG : ContinuousOn G s) : ContinuousOn (graphMap G) s := by
  have he : graphMap G = fun z => graphInl N n z + graphInr N n (G z) := by
    funext z
    change graphPair z (G z) = graphPair z 0 + graphPair 0 (G z)
    rw [← graphPair_add,add_zero,zero_add]
  rw [he]
  exact (graphInl N n).continuous.continuousOn.add
    ((graphInr N n).continuous.comp_continuousOn hG)

end ManifoldGraph
end MultilinearRotationalCurvature
