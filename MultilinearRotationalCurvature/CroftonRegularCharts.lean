/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonCounting
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Bases
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Countable injective Borel partitions of regular loci of C¹ maps. -/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped Topology Function
namespace MultilinearRotationalCurvature.Crofton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def regularPoints (f : E → E) : Set E := {x | (fderiv ℝ f x).det ≠ 0}

theorem regularPoints_measurable (f : E → E) : MeasurableSet (regularPoints f) :=
  (measurableSet_singleton (0 : ℝ)).compl.preimage
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem regularPoints_open (f : E → E) (hf : ContDiff ℝ 1 f) :
    IsOpen (regularPoints f) := by
  exact isClosed_singleton.isOpen_compl.preimage
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by norm_num)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_regular_local_chart_at (f : E → E) {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hx : x ∈ regularPoints f) :
    ∃ c : OpenPartialHomeomorph E E, (c : E → E) = f ∧ x ∈ c.source := by
  let L := fderiv ℝ f x
  have hu : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  have hb : Function.Bijective L := (Module.End.isUnit_iff _).mp hu
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
    simpa [e, ContinuousLinearEquiv.coe_ofBijective] using
      hf.hasStrictFDerivAt (by norm_num)
  exact ⟨hd.toOpenPartialHomeomorph f, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

/-- The regular part of any Borel domain admits a countable disjoint Borel
partition on each piece of which the map is injective. -/
theorem exists_regular_partition_of_contDiffAt (f : E → E)
    (s : Set E) (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ t : ℕ → Set E, (∀ i, MeasurableSet (t i)) ∧
      Pairwise (Disjoint on t) ∧ (∀ i, InjOn f (t i)) ∧
      s ∩ regularPoints f = ⋃ i, t i := by
  classical
  let R := s ∩ regularPoints f
  have hR : MeasurableSet R := hs.inter (regularPoints_measurable f)
  by_cases he : R = ∅
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, ?_, fun _ => Set.injOn_empty _, ?_⟩
    · intro i j _; exact disjoint_bot_left
    · simp [R, he]
  have hne : R.Nonempty := Set.nonempty_iff_ne_empty.mpr he
  choose c hc hm using (fun x : R => exists_regular_local_chart_at f (hf x.1 x.2.1) x.2.2)
  obtain ⟨T, hTc, hcover⟩ := isOpen_iUnion_countable (fun x : R => (c x).source)
    (fun x => (c x).open_source)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have hh : x ∈ ⋃ a : R, (c a).source := mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a, ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,_⟩ := mem_iUnion.mp ha
    exact ⟨a,haT⟩
  obtain ⟨e,he⟩ := hTc.exists_eq_range hTne
  let U : ℕ → Set E := fun i => (c (e i)).source
  have hcov : R ⊆ ⋃ i, U i := by
    intro x hx
    have hh : x ∈ ⋃ a : R, (c a).source := mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,haO⟩ := mem_iUnion.mp ha
    rw [he] at haT
    obtain ⟨i,rfl⟩ := haT
    exact mem_iUnion.mpr ⟨i,haO⟩
  let t : ℕ → Set E := fun i => R ∩ disjointed U i
  have ht (i) : MeasurableSet (t i) := hR.inter
    (MeasurableSet.disjointed (fun j => (c (e j)).open_source.measurableSet) i)
  have hd : Pairwise (Disjoint on t) :=
    pairwise_disjoint_mono (disjoint_disjointed _) (fun _ => inter_subset_right)
  refine ⟨t, ht, hd, ?_, ?_⟩
  · intro i x hx y hy hxy
    have hxU := disjointed_subset U i hx.2
    have hyU := disjointed_subset U i hy.2
    exact (c (e i)).injOn hxU hyU (by rw [hc]; exact hxy)
  · change R = ⋃ i, R ∩ disjointed U i
    rw [← inter_iUnion, iUnion_disjointed]
    exact (inter_eq_self_of_subset_left hcov).symm

theorem exists_regular_partition (f : E → E) (hf : ContDiff ℝ 1 f)
    (s : Set E) (hs : MeasurableSet s) :
    ∃ t : ℕ → Set E, (∀ i, MeasurableSet (t i)) ∧
      Pairwise (Disjoint on t) ∧ (∀ i, InjOn f (t i)) ∧
      s ∩ regularPoints f = ⋃ i, t i :=
  exists_regular_partition_of_contDiffAt f s hs (fun _ _ => hf.contDiffAt)

end MultilinearRotationalCurvature.Crofton
