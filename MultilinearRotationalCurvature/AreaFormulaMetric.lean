/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaPrelim

/-! Relative Lipschitz comparisons for the injective area formula. -/
noncomputable section
open MeasureTheory Set Module
open scoped NNReal ENNReal
namespace MultilinearRotationalCurvature.AreaFormula

/-- Compare two parametrized images by a relative Lipschitz bound. -/
theorem image_measure_le_of_dist_le {X Y Z : Type*}
    [MetricSpace Y] [MetricSpace Z] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    (s : Set X) (a : X → Y) (f : X → Z) (ha : InjOn a s) (K : ℝ≥0) (d : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (a x) (a y)) :
    Measure.euclideanHausdorffMeasure d (f '' s) ≤
      (K : ℝ≥0∞)^d * Measure.euclideanHausdorffMeasure d (a '' s) := by
  classical
  let g : Y → Z := fun z => if hz : z ∈ a '' s then f hz.choose else Classical.choice inferInstance
  have hg (x : X) (hx : x ∈ s) : g (a x) = f x := by
    have hz : a x ∈ a '' s := mem_image_of_mem a hx
    dsimp only [g]
    rw [dite_eq_left hz]
    exact congrArg f (ha hz.choose_spec.1 hx hz.choose_spec.2)
  have hLip : LipschitzOnWith K g (a '' s) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg x hx, hg y hy]
    exact h x hx y hy
  have he : g '' (a '' s) = f '' s := by
    rw [image_image]
    apply image_congr
    exact hg
  rw [← he]
  exact lipschitzOn_euclideanHausdorffMeasure_image_le hLip d

variable {r n : ℕ}

/-- The comparison used for the upper area estimate, after an invertible
linear change of metric in the source. -/
theorem approximate_image_le (A : (EuclideanSpace ℝ (Fin r)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (B : (EuclideanSpace ℝ (Fin r)) →L[ℝ] (EuclideanSpace ℝ (Fin r)))
    (hB : Function.Injective B) (s : Set (EuclideanSpace ℝ (Fin r))) (f : (EuclideanSpace ℝ (Fin r)) → (EuclideanSpace ℝ (Fin n))) (δ : ℝ≥0)
    (hf : ApproximatesLinearOn f A s δ) (K : ℝ≥0)
    (hmetric : ∀ u, ‖A u‖ + δ * ‖u‖ ≤ K * ‖B u‖) :
    Measure.euclideanHausdorffMeasure r (f '' s) ≤
      (K : ℝ≥0∞)^r * ENNReal.ofReal B.toLinearMap.normDet * volume s := by
  have hc : Measure.euclideanHausdorffMeasure r (f '' s) ≤
      (K : ℝ≥0∞)^r * Measure.euclideanHausdorffMeasure r (B '' s) := by
    apply image_measure_le_of_dist_le s B f hB.injOn K r
    intro x hx y hy
    simp only [dist_eq_norm, ← map_sub]
    calc
      ‖f x - f y‖ ≤ ‖A (x-y)‖ + ‖f x - f y - A (x-y)‖ := by
        simpa only [add_sub_cancel] using norm_add_le (A (x-y)) (f x-f y-A (x-y))
      _ ≤ ‖A (x-y)‖ + δ * ‖x-y‖ := add_le_add le_rfl (hf x hx y hy)
      _ ≤ _ := hmetric (x-y)
  have he := B.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  simp only [finrank_euclideanSpace_fin] at he
  change Measure.euclideanHausdorffMeasure r (B '' s) = _ at he
  rw [he] at hc
  simpa only [mul_assoc] using hc

end MultilinearRotationalCurvature.AreaFormula
