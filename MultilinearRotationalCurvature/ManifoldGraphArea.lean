/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.ManifoldGraphCharts

/-! Global area of a graph over a regular C¹ level set. -/
noncomputable section
open Module MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Function ContDiff
namespace MultilinearRotationalCurvature
namespace ManifoldGraph
variable {N q m n : ℕ}

/-- The graph area formula on an arbitrary Borel part of the regular level
set. No finite-area or global Lipschitz hypothesis is required. -/
theorem regular_graph_area (hdim : q+m=N) (P : Space N → Space q)
    (hP : ContDiff ℝ 1 P) (G : Space N → Space n)
    (s : Set (Space N)) (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet P)
    (hG : ∀ x ∈ s, DifferentiableAt ℝ G x) :
    (∫⁻ x in s, ENNReal.ofReal (graphTangentJacobian P G x)
      ∂Measure.euclideanHausdorffMeasure m) =
      Measure.euclideanHausdorffMeasure m (graphMap G '' s) := by
  classical
  by_cases he : s = ∅
  · simp only [he,Measure.restrict_empty,lintegral_zero_measure,Set.image_empty,measure_empty]
  have hne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr he
  choose C hC using fun x : s => exists_regular_chart hdim P hP x.1 (hsub x.2)
  obtain ⟨T,hTc,hcover⟩ := isOpen_iUnion_countable (fun x : s => (C x).ambient)
    (fun x => (C x).ambient_open)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have hh : x ∈ ⋃ a : s, (C a).ambient := mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,_⟩ := mem_iUnion.mp ha
    exact ⟨a,haT⟩
  obtain ⟨e,he⟩ := hTc.exists_eq_range hTne
  let c : ℕ → RegularChart P m := fun j => C (e j)
  have hscov : s ⊆ ⋃ j, (c j).ambient := by
    intro x hx
    have hh : x ∈ ⋃ a : s, (C a).ambient := mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,haO⟩ := mem_iUnion.mp ha
    rw [he] at haT
    obtain ⟨j,rfl⟩ := haT
    exact mem_iUnion.mpr ⟨j,haO⟩
  let v : ℕ → Set (Space N) := disjointed (fun j => (c j).ambient)
  let t : ℕ → Set (Space N) := fun j => s ∩ v j
  have hv (j : ℕ) : MeasurableSet (v j) :=
    MeasurableSet.disjointed (fun i => (c i).ambient_open.measurableSet) j
  have ht (j : ℕ) : MeasurableSet (t j) := hs.inter (hv j)
  have hdisj : Pairwise (Disjoint on t) :=
    pairwise_disjoint_mono (disjoint_disjointed _) (fun j => inter_subset_right)
  have hst : s = ⋃ j, t j := by
    rw [show (⋃ j, t j) = s ∩ ⋃ j, v j from (inter_iUnion s v).symm]
    rw [show (⋃ j, v j) = ⋃ j, (c j).ambient from iUnion_disjointed]
    exact (inter_eq_self_of_subset_left hscov).symm
  have hpiece (j : ℕ) :
      (∫⁻ x in t j, ENNReal.ofReal (graphTangentJacobian P G x)
        ∂Measure.euclideanHausdorffMeasure m) =
      Measure.euclideanHausdorffMeasure m (graphMap G '' t j) := by
    apply (c j).graph_area hdim hP G (t j) (ht j)
    · intro x hx
      exact ⟨hsub hx.1,disjointed_subset (fun j => (c j).ambient) j hx.2⟩
    · intro x hx
      exact hG x hx.1
  have hg (j : ℕ) : MeasurableSet (graphMap G '' t j) :=
    (ht j).image_of_continuousOn_injOn
      (graphMap_continuousOn G (t j) (fun x hx => (hG x hx.1).continuousAt.continuousWithinAt))
      (graphMap_injective G).injOn
  calc
    _ = ∑' j, ∫⁻ x in t j, ENNReal.ofReal (graphTangentJacobian P G x)
        ∂Measure.euclideanHausdorffMeasure m := by
      conv_lhs => rw [hst]
      exact lintegral_iUnion ht hdisj (fun x => ENNReal.ofReal (graphTangentJacobian P G x))
    _ = ∑' j, Measure.euclideanHausdorffMeasure m (graphMap G '' t j) := tsum_congr hpiece
    _ = _ := by
      conv_rhs => rw [hst,image_iUnion]
      symm
      apply measure_iUnion
      · intro i j hij
        exact Disjoint.image (hdisj hij) (graphMap_injective G).injOn
          (subset_univ _) (subset_univ _)
      · exact hg

/-- Original half-scaled graph formulation. -/
theorem regular_level_graph_area (hdim : q+m=N) (P : Space N → Space q)
    (hP : ContDiff ℝ 1 P) (G : Space N → Space n) (U : Set (Space N))
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) :
    (∫⁻ x in regularZeroSet P ∩ Metric.ball 0 1 ∩ U,
      ENNReal.ofReal (graphTangentJacobian P G x) ∂Measure.euclideanHausdorffMeasure m) =
      ENNReal.ofReal ((2:ℝ)^m) * Measure.euclideanHausdorffMeasure m
        (scaledGraph G '' (regularZeroSet P ∩ Metric.ball 0 1 ∩ U)) := by
  rw [scaled_graph_area]
  exact regular_graph_area hdim P hP G _
    (((regular_zero_measurable P hP).inter measurableSet_ball).inter hU.measurableSet)
    (fun x hx => hx.1.1)
    (fun x hx => ((hG x hx.2).differentiableWithinAt (by norm_num)).differentiableAt (hU.mem_nhds hx.2))

end ManifoldGraph
end MultilinearRotationalCurvature
