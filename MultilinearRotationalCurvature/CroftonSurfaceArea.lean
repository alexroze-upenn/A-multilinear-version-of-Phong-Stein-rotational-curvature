/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonSurfaceChart

/-! The fixed-projection Crofton formula on a regular C¹ level manifold. -/
noncomputable section
open Module MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Function
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

/-- Extended cardinality is countably additive on disjoint sets, without
requiring ambient measurability of those sets. -/
theorem encard_iUnion_disjoint {E : Type*} (s : ℕ → Set E)
    (hd : Pairwise (Disjoint on s)) :
    (⋃ i, s i).encard.toENNReal = ∑' i, (s i).encard.toENNReal := by
  let : MeasurableSpace E := ⊤
  have hm (t : Set E) : MeasurableSet t := by trivial
  rw [← Measure.count_apply (hm (⋃ i, s i)), measure_iUnion hd (fun i => hm (s i))]
  exact tsum_congr (fun i => Measure.count_apply (hm (s i)))

theorem surfaceFiberCount_iUnion (F : Space N → Space q) (L : Space N →L[ℝ] Space m)
    (s : ℕ → Set (Space N)) (hd : Pairwise (Disjoint on s)) (t : Space m) :
    surfaceFiberCount F L (⋃ i, s i) t = ∑' i, surfaceFiberCount F L (s i) t := by
  have he : surfaceFiber F L (⋃ i, s i) t = ⋃ i, surfaceFiber F L (s i) t := by
    ext x
    constructor
    · rintro ⟨hx,hL,hr⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hi,hL,hr⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i,hi.1⟩,hi.2⟩
  unfold surfaceFiberCount
  rw [he]
  apply encard_iUnion_disjoint
  exact pairwise_disjoint_mono hd (fun i => fun _ hx => hx.1)

/-- Projection counting on any Borel part of a regular level manifold. The
measure is the standard Euclidean-normalized Hausdorff measure; counts and
integrals may be infinite. -/
theorem regular_level_projection_area (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (L : Space N →L[ℝ] Space m)
    (s : Set (Space N)) (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet F) :
    Measurable (surfaceFiberCount F L s) ∧
    (∫⁻ x in s, ENNReal.ofReal (tangentJacobian F L x)
      ∂Measure.euclideanHausdorffMeasure m) = ∫⁻ t, surfaceFiberCount F L s t := by
  classical
  by_cases he : s = ∅
  · subst s
    have hz : surfaceFiberCount F L ∅ = fun _ => 0 := by
      funext y
      simp [surfaceFiberCount,surfaceFiber]
    constructor
    · rw [hz]; exact measurable_const
    · simp [hz]
  have hne := Set.nonempty_iff_ne_empty.mpr he
  choose C hC using (fun x : s => exists_regular_chart hdim F hF x.1 (hsub x.2))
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
  let c : ℕ → RegularChart F m := fun i => C (e i)
  have hscov : s ⊆ ⋃ i, (c i).ambient := by
    intro x hx
    have hh : x ∈ ⋃ a : s, (C a).ambient := mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,haO⟩ := mem_iUnion.mp ha
    rw [he] at haT
    obtain ⟨i,rfl⟩ := haT
    exact mem_iUnion.mpr ⟨i,haO⟩
  let v : ℕ → Set (Space N) := disjointed (fun i => (c i).ambient)
  let t : ℕ → Set (Space N) := fun i => s ∩ v i
  have hv (i) : MeasurableSet (v i) :=
    MeasurableSet.disjointed (fun j => (c j).ambient_open.measurableSet) i
  have ht (i) : MeasurableSet (t i) := hs.inter (hv i)
  have hd : Pairwise (Disjoint on t) :=
    pairwise_disjoint_mono (disjoint_disjointed _) (fun i => inter_subset_right)
  have hst : s = ⋃ i, t i := by
    rw [show (⋃ i, t i) = s ∩ ⋃ i, v i from (inter_iUnion s v).symm]
    rw [show (⋃ i, v i) = ⋃ i, (c i).ambient from iUnion_disjointed]
    exact (inter_eq_self_of_subset_left hscov).symm
  have hp (i) := chart_projection_area hdim F hF (c i) L (t i) (ht i)
    (fun x hx => ⟨hsub hx.1,disjointed_subset (fun j => (c j).ambient) i hx.2⟩)
  have hcount : surfaceFiberCount F L s = fun y => ∑' i, surfaceFiberCount F L (t i) y := by
    funext y
    rw [hst]
    exact surfaceFiberCount_iUnion F L t hd y
  refine ⟨?_,?_⟩
  · rw [hcount]
    exact Measurable.tsum (fun i => (hp i).1)
  · calc
      _ = ∑' i, ∫⁻ x in t i, ENNReal.ofReal (tangentJacobian F L x)
          ∂Measure.euclideanHausdorffMeasure m := by
        conv_lhs => rw [hst]
        exact lintegral_iUnion ht hd _
      _ = ∑' i, ∫⁻ y, surfaceFiberCount F L (t i) y := tsum_congr (fun i => (hp i).2)
      _ = ∫⁻ y, ∑' i, surfaceFiberCount F L (t i) y :=
        (lintegral_tsum (fun i => (hp i).1.aemeasurable)).symm
      _ = _ := by rw [hcount]

/-- The regular-level count is exactly the transverse count in the existing
Crofton interface; regularity of F is implied by the combined rank condition. -/
theorem transverseSlice_eq_surfaceFiber (F : Space N → Space q) (hF : ContDiff ℝ 1 F)
    (L : Space N →L[ℝ] Space m) (t : Space m) :
    transverseSlice F (L,t) = surfaceFiber F L (regularZeroSet F ∩ Metric.ball 0 1) t := by
  ext x
  constructor
  · rintro ⟨hb,hzero,hLt,hr⟩
    exact ⟨⟨⟨hzero,((slicedSystem_surjective_iff F hF L t x).mp hr).1⟩,hb⟩,hLt,hr⟩
  · rintro ⟨⟨hx,hb⟩,hLt,hr⟩
    exact ⟨hb,hx.1,hLt,hr⟩

/-- Step 3 in the exact dimensions and with the exact transverse-slice
predicate of the original external interface. -/
theorem transverseSlice_projection_area (N m : ℕ) (hm : m ≤ N)
    (F : Space N → Space (N-m)) (hF : ContDiff ℝ 1 F) (L : Space N →L[ℝ] Space m) :
    Measurable (fun t : Space m => (transverseSlice F (L,t)).encard.toENNReal) ∧
    (∫⁻ t : Space m, (transverseSlice F (L,t)).encard.toENNReal) =
      ∫⁻ x in regularZeroSet F ∩ Metric.ball 0 1,
        ENNReal.ofReal (tangentJacobian F L x) ∂Measure.euclideanHausdorffMeasure m := by
  have hcount : (fun t : Space m => (transverseSlice F (L,t)).encard.toENNReal) =
      surfaceFiberCount F L (regularZeroSet F ∩ Metric.ball 0 1) := by
    funext t
    rw [transverseSlice_eq_surfaceFiber F hF L t]
    rfl
  obtain ⟨hM,hI⟩ := regular_level_projection_area (Nat.sub_add_cancel hm) F hF L
    (regularZeroSet F ∩ Metric.ball 0 1)
    ((regular_zero_measurable F hF).inter measurableSet_ball) inter_subset_left
  rw [hcount]
  exact ⟨hM,hI.symm⟩

end MultilinearRotationalCurvature.Crofton
