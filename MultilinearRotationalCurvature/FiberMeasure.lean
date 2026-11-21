/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDerivatives
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Borel regular fibers and translation of their surface integrals. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature

theorem yDifferential_ne_zero_iff {n : ℕ} (π : Space n × Space n → ℝ) (x y : Space n) :
    yDifferential π x y ≠ 0 ↔ fderiv ℝ (fun v => π (x,v)) y ≠ 0 := by
  constructor
  · intro h hz
    apply h
    exact congrArg ContinuousLinearMap.toLinearMap hz
  · intro h hz
    apply h
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Space n →ₗ[ℝ] ℝ => L v) hz

theorem regularFiber_measurable {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (x : Space n) : MeasurableSet (regularFiber π x) := by
  have hpair : Continuous (fun y : Space n => (x,y)) := continuous_const.prodMk continuous_id
  have h0 : MeasurableSet {y : Space n | π (x,y) = 0} :=
    (isClosed_eq (hπ.contDiff.continuous.comp hpair) continuous_const).measurableSet
  have h1 : MeasurableSet {y : Space n | fderiv ℝ (fun v => π (x,v)) y ≠ 0} :=
    (isClosed_singleton.isOpen_compl.preimage (hπ.continuous_y_fderiv.comp hpair)).measurableSet
  have h2 : MeasurableSet {y : Space n | xNormal π x y ≠ 0} :=
    (isClosed_singleton.isOpen_compl.preimage
      (hπ.joint_xNormal_contDiff.continuous.comp hpair)).measurableSet
  convert h0.inter (h1.inter h2) using 1
  ext y
  simp only [regularFiber, Set.mem_setOf_eq, Set.mem_inter_iff, yDifferential_ne_zero_iff]

theorem setLIntegral_translate {n m : ℕ} (c : Space n) (s : Set (Space n))
    (hs : MeasurableSet s) (f : Space n → ℝ≥0∞) :
    (∫⁻ y in s, f y ∂Measure.euclideanHausdorffMeasure m) =
      ∫⁻ u in (fun u => c+u) ⁻¹' s, f (c+u) ∂Measure.euclideanHausdorffMeasure m := by
  have hpre : MeasurableSet ((fun u : Space n => c+u) ⁻¹' s) :=
    hs.preimage (continuous_const.add continuous_id).measurable
  have h := MeasurePreserving.lintegral_map_equiv (s.indicator f)
    (IsometryEquiv.addLeft c).toHomeomorph.toMeasurableEquiv
    ((IsometryEquiv.addLeft c).measurePreserving_euclideanHausdorffMeasure m)
  change (∫⁻ y, s.indicator f y ∂Measure.euclideanHausdorffMeasure m) =
    ∫⁻ u, s.indicator f (c+u) ∂Measure.euclideanHausdorffMeasure m at h
  have he : (fun u : Space n => s.indicator f (c+u)) =
      ((fun u => c+u) ⁻¹' s).indicator (fun u => f (c+u)) := by
    funext u
    by_cases hu : c+u ∈ s <;> simp [hu]
  rw [lintegral_indicator hs, he, lintegral_indicator hpre] at h
  exact h


theorem setLIntegral_inter_eq_of_support_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s t : Set X) (ht : MeasurableSet t) (f : X → ℝ≥0∞)
    (hf : Function.support f ⊆ t) :
    (∫⁻ y in s, f y ∂μ) = ∫⁻ y in s ∩ t, f y ∂μ := by
  have h := setLIntegral_eq_of_support_subset (μ := μ.restrict s) hf
  rw [Measure.restrict_restrict ht, Set.inter_comm t s] at h
  exact h.symm

end MultilinearRotationalCurvature
