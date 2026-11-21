/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.SurfaceArea

/-! Finiteness of Ω, including affine planes containing the origin. -/
noncomputable section
open Module MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature

theorem blOmega_ne_top_of_injective {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (ε : ℝ) :
    blOmega W v B ε ≠ ⊤ := by
  by_cases hv : v ∈ B.range
  · let C := W.comp B
    let R := C.range
    have hr : finrank ℝ R=r := by
      simpa only [finrank_euclideanSpace_fin] using
        LinearMap.finrank_range_of_inj (f := C.toLinearMap) (hW.comp hB)
    have hvW : W v ∈ R := by
      obtain ⟨y, hy⟩ := hv
      exact ⟨y, by simpa [C] using congrArg W hy⟩
    have hsub : angularMap W B v '' Metric.ball 0 ε ⊆
        R.subtype '' Metric.closedBall (0 : R) 1 := by
      rintro _ ⟨x, _, rfl⟩
      have hmem : angularMap W B v x ∈ R := by
        apply R.smul_mem
        simpa only [map_add, C, ContinuousLinearMap.comp_apply] using R.add_mem hvW (show C x ∈ R from ⟨x, rfl⟩)
      refine ⟨⟨angularMap W B v x, hmem⟩, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖angularMap W B v x‖ ≤ 1
      by_cases h : W (v+B x)=0
      · simp [angularMap, h]
      · exact (norm_smul_inv_norm h).le
    have hm : Measure.euclideanHausdorffMeasure r
        (R.subtype '' Metric.closedBall (0 : R) 1) = volume (Metric.closedBall (0 : R) 1) := by
      have h := R.subtype.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
        (Metric.closedBall (0 : R) 1)
      simpa only [hr, LinearMap.normDet_subtype, ENNReal.ofReal_one, one_mul] using h
    apply ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [hm]
    exact (isCompact_closedBall (0 : R) 1).measure_lt_top.ne
  · exact blOmega_ne_top W v B hW hB hv ε

end MultilinearRotationalCurvature
