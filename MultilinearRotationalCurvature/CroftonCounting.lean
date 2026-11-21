/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Counting fibers through a countable disjoint Borel partition into
injective pieces. This is independent of any Crofton assumption. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Function
namespace MultilinearRotationalCurvature.Crofton

/-- Extended cardinality of a fiber inside a specified domain. -/
def fiberCount {E F : Type*} (f : E → F) (s : Set E) (y : F) : ℝ≥0∞ :=
  ({x | x ∈ s ∧ f x = y}).encard.toENNReal

theorem fiberCount_of_injOn {E F : Type*} (f : E → F) (s : Set E)
    (hf : InjOn f s) (y : F) :
    fiberCount f s y = (f '' s).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ f '' s
  · obtain ⟨a, ha, hay⟩ := hy
    have he : {x | x ∈ s ∧ f x = y} = {a} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_singleton_iff.mpr (hf hx.1 ha (hx.2.trans hay.symm))
      · rintro rfl
        exact ⟨ha, hay⟩
    simp [fiberCount, he, Set.indicator_of_mem (show y ∈ f '' s from ⟨a, ha, hay⟩)]
  · have he : {x | x ∈ s ∧ f x = y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x, hx.1, hx.2⟩
    simp [fiberCount, he, hy]

section Partition
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSingletonClass F]

/-- Pointwise counting identity, including infinite fibers. -/
theorem fiberCount_iUnion (f : E → F) (hf : Measurable f)
    (s : ℕ → Set E) (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Disjoint on s)) (hinj : ∀ i, InjOn f (s i)) (y : F) :
    fiberCount f (⋃ i, s i) y =
      ∑' i, (f '' s i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let a : ℕ → Set E := fun i => {x | x ∈ s i ∧ f x = y}
  have ha (i) : MeasurableSet (a i) :=
    (hs i).inter (hf (measurableSet_singleton y))
  have he : {x | x ∈ ⋃ i, s i ∧ f x = y} = ⋃ i, a i := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hi, hxy⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i, hi.1⟩, hi.2⟩
  have had : Pairwise (Disjoint on a) :=
    pairwise_disjoint_mono hdisj (fun i => fun _ hx => hx.1)
  calc
    fiberCount f (⋃ i, s i) y = (Measure.count : Measure E) (⋃ i, a i) := by
      rw [Measure.count_apply (MeasurableSet.iUnion ha), ← he]
      rfl
    _ = ∑' i, (Measure.count : Measure E) (a i) := measure_iUnion had ha
    _ = _ := by
      apply tsum_congr
      intro i
      rw [Measure.count_apply (ha i)]
      exact fiberCount_of_injOn f (s i) (hinj i) y

/-- Borel images of the pieces give Borel measurability of the counting
function, rather than merely almost-everywhere measurability. -/
theorem measurable_fiberCount_iUnion (f : E → F) (hf : Measurable f)
    (s : ℕ → Set E) (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Disjoint on s)) (hinj : ∀ i, InjOn f (s i))
    (himage : ∀ i, MeasurableSet (f '' s i)) :
    Measurable (fiberCount f (⋃ i, s i)) := by
  have he : fiberCount f (⋃ i, s i) =
      fun y => ∑' i, (f '' s i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (fiberCount_iUnion f hf s hs hdisj hinj)
  rw [he]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))

end Partition
end MultilinearRotationalCurvature.Crofton
