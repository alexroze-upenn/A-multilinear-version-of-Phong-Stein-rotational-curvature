/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaimGeometry

/-! Symmetric rectangles and halfspace volume for the geometric lower bound. -/
noncomputable section
open Module MeasureTheory Set
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- A rectangle in orthonormal coordinates. -/
def singularBox {r : ℕ} (U : Space r ≃ₗᵢ[ℝ] Space r) (δ : Fin r → ℝ) : Set (Space r) :=
  {z | ∀ i, |(U z) i| ≤ δ i}

theorem singularBox_measurable {r : ℕ} (U : Space r ≃ₗᵢ[ℝ] Space r) (δ : Fin r → ℝ) :
    MeasurableSet (singularBox U δ) := by
  simp only [singularBox, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact isClosed_le (by fun_prop) continuous_const |>.measurableSet

theorem singularBox_volume {r : ℕ} (U : Space r ≃ₗᵢ[ℝ] Space r) (δ : Fin r → ℝ) :
    volume (singularBox U δ) = ∏ i, ENNReal.ofReal (2 * δ i) := by
  have hset : singularBox U δ = U ⁻¹' {y : Space r | ∀ i, y i ∈ Icc (-δ i) (δ i)} := by
    ext z
    simp [singularBox, abs_le]
  rw [hset, U.measurePreserving.measure_preimage (by measurability), volume_coordinate_box]
  congr 1
  funext i
  congr 1
  ring

/-- A symmetric measurable rectangle loses at most half its volume on imposing
one homogeneous halfspace condition. This includes the zero functional and r=0. -/
theorem singularBox_half_volume {r : ℕ} (U : Space r ≃ₗᵢ[ℝ] Space r)
    (δ : Fin r → ℝ) (φ : Space r →L[ℝ] ℝ) :
    volume (singularBox U δ) ≤
      2 * volume (singularBox U δ ∩ {z | φ z ≤ 0}) := by
  let H := singularBox U δ ∩ {z | φ z ≤ 0}
  have hneg : volume (Neg.neg ⁻¹' H) = volume H := by
    convert Measure.measure_neg volume H using 1
  have hcover : singularBox U δ ⊆ H ∪ (Neg.neg ⁻¹' H) := by
    intro z hz
    by_cases hh : φ z ≤ 0
    · exact Or.inl ⟨hz, hh⟩
    · apply Or.inr
      refine ⟨?_, ?_⟩
      · simpa [singularBox, map_neg, abs_neg] using hz
      · change φ (-z) ≤ 0
        rw [map_neg]
        linarith
  calc
    _ ≤ volume (H ∪ (Neg.neg ⁻¹' H)) := measure_mono hcover
    _ ≤ volume H + volume (Neg.neg ⁻¹' H) := measure_union_le _ _
    _ = _ := by rw [hneg, two_mul]

/-- The Euclidean norm is at most the sum of the absolute coordinates. -/
theorem euclidean_norm_le_sum_abs {r : ℕ} (z : Space r) :
    ‖z‖ ≤ ∑ i, |z i| := by
  calc
    _ = ‖∑ i, z i • EuclideanSpace.basisFun (Fin r) ℝ i‖ := by
      exact (congrArg norm ((EuclideanSpace.basisFun (Fin r) ℝ).sum_repr z)).symm
    _ ≤ ∑ i, ‖z i • EuclideanSpace.basisFun (Fin r) ℝ i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul]

end MultilinearRotationalCurvature
