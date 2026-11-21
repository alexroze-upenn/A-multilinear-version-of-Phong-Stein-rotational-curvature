/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaimBox

/-! Area lower bound on a controlled half-rectangle. -/
noncomputable section
open Module MeasureTheory
open scoped InnerProductSpace ENNReal BigOperators
namespace MultilinearRotationalCurvature

theorem unit_normal_not_mem {r n : ℕ} (v : Space n) (C : Space r →L[ℝ] Space n)
    (hv : ‖v‖ = 1) (horth : ∀ z, inner ℝ v (C z) = 0) : v ∉ C.range := by
  rintro ⟨z, hz⟩
  change C z = v at hz
  have h := horth z
  rw [hz, real_inner_self_eq_norm_sq, hv] at h
  norm_num at h

/-- A subset of the safe halfspace with ‖Cz‖≤1 has a uniform Jacobian bound. -/
theorem radial_halfspace_area_lower {r n : ℕ} (v : Space n)
    (A : Space r →L[ℝ] Space n) (hv : ‖v‖ = 1)
    (hC : Function.Injective (perpDerivative v A)) (ε : ℝ)
    (s : Set (Space r)) (hs : MeasurableSet s)
    (hball : ∀ z ∈ s, ‖z‖ < ε)
    (hhalf : ∀ z ∈ s, inner ℝ v (A z) ≤ 0)
    (hbound : ∀ z ∈ s, ‖perpDerivative v A z‖ ≤ 1) :
    ENNReal.ofReal ((perpDerivative v A).toLinearMap.normDet / (2:ℝ)^(r+1)) * volume s ≤
      blOmega (ContinuousLinearMap.id ℝ (Space n)) v A ε := by
  let C := perpDerivative v A
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have horth := perpDerivative_orthogonal v A hv0
  have hnormal := unit_normal_not_mem v C hv horth
  have hQ : blQ (ContinuousLinearMap.id ℝ (Space n)) v C = C.toLinearMap.normDet := by
    change (augmentedMap v C).toLinearMap.normDet = _
    rw [augmented_normDet_orthogonal v C horth, hv, one_mul]
  have hk (z : Space r) (hz : z ∈ s) : ((2:ℝ)^(r+1))⁻¹ ≤ surfaceKernel
      (ContinuousLinearMap.id ℝ (Space n)) v C z := by
    change ((2:ℝ)^(r+1))⁻¹ ≤ (‖v+C z‖^(r+1))⁻¹
    have hn := affine_normal_nonzero C v hnormal z
    exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hn) _)
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by rw [hv]; linarith [hbound z hz])) _)
  have himage : angularMap (ContinuousLinearMap.id ℝ (Space n)) C v '' s ⊆
      angularMap (ContinuousLinearMap.id ℝ (Space n)) A v '' Metric.ball 0 ε := by
    apply Set.Subset.trans (Set.image_mono ?_) (radial_halfspace_image_subset v A hv ε)
    intro z hz
    exact ⟨hball z hz, hhalf z hz⟩
  calc
    _ = ENNReal.ofReal (C.toLinearMap.normDet) *
        ∫⁻ _ in s, ENNReal.ofReal (((2:ℝ)^(r+1))⁻¹) := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        ← mul_assoc, ← ENNReal.ofReal_mul C.toLinearMap.normDet_nonneg]
      rfl
    _ ≤ ENNReal.ofReal (C.toLinearMap.normDet) *
        ∫⁻ z in s, ENNReal.ofReal (surfaceKernel (ContinuousLinearMap.id ℝ (Space n)) v C z) := by
      apply mul_le_mul' le_rfl
      exact setLIntegral_mono' hs (fun z hz => ENNReal.ofReal_le_ofReal (hk z hz))
    _ = Measure.euclideanHausdorffMeasure r
        (angularMap (ContinuousLinearMap.id ℝ (Space n)) C v '' s) := by
      rw [surface_area_image _ v C Function.injective_id hC hnormal s hs, hQ]
    _ ≤ _ := measure_mono himage

end MultilinearRotationalCurvature
