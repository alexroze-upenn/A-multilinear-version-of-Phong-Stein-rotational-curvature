/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonChartTonelli

/-! Matching full offset integration to the normalized slice probability. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

def offsetMass (m : ℕ) : ℝ≥0∞ := volume (Metric.ball (0 : Space m) 1)

theorem offsetMass_pos (m : ℕ) : 0 < offsetMass m := Metric.measure_ball_pos volume 0 zero_lt_one

theorem offsetMass_lt_top (m : ℕ) : offsetMass m < ⊤ := measure_ball_lt_top

theorem ballProbability_lintegral_of_zero (f : Space m → ℝ≥0∞)
    (hf : ∀ t ∉ Metric.ball 0 1, f t = 0) :
    (∫⁻ t, f t ∂ballProbability (Fin m)) = (offsetMass m)⁻¹ * ∫⁻ t, f t := by
  have hi : (Metric.ball (0 : Space m) 1).indicator f = f := by
    funext t
    by_cases ht : t ∈ Metric.ball 0 1
    · exact indicator_of_mem ht f
    · rw [indicator_of_notMem ht,hf t ht]
  unfold ballProbability ProbabilityTheory.cond offsetMass
  rw [lintegral_smul_measure,← lintegral_indicator measurableSet_ball,hi]
  rfl

theorem surfaceFiberCount_zero_outside (F : Space N → Space q) (L : Space N →L[ℝ] Space m)
    (hL : ‖L‖ ≤ 1) (s : Set (Space N)) (hs : s ⊆ Metric.ball 0 1)
    (t : Space m) (ht : t ∉ Metric.ball 0 1) : surfaceFiberCount F L s t = 0 := by
  have ht' : 1 ≤ ‖t‖ := not_lt.mp (by simpa only [Metric.mem_ball,dist_zero_right] using ht)
  have he : surfaceFiber F L s t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hLt,_⟩
    have hmem : x ∈ {x | x ∈ Metric.ball 0 1 ∧ L x = t} := ⟨hs hx,hLt⟩
    rw [slice_empty_of_offset_outside L hL t ht'] at hmem
    exact hmem
  simp [surfaceFiberCount,he]

theorem chart_probability_average (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (c : RegularChart F m) (s : Set (Space N))
    (hs : MeasurableSet s) (hsub : s ⊆ regularZeroSet F ∩ c.ambient)
    (hball : s ⊆ Metric.ball 0 1) (κ : ℝ)
    (havg : ∀ x ∈ regularZeroSet F,
      (∫⁻ A, ENNReal.ofReal (tangentJacobian F (matrixMap N m A) x)
        ∂ballProbability (Fin m × Fin N)) = ENNReal.ofReal κ) :
    (∫⁻ p : CroftonParameters N m, surfaceFiberCount F p.1 s p.2 ∂sliceProbability N m) =
      ((offsetMass m)⁻¹ * ENNReal.ofReal κ) * Measure.euclideanHausdorffMeasure m s := by
  have hm := measurable_chart_matrix_count hdim F hF c s hs hsub
  have hm' := measurable_chart_surface_count hdim F hF c s hs hsub
  rw [sliceProbability,lintegral_map hm' (parameterMap_continuous N m).measurable]
  change (∫⁻ p : MatrixCoordinates N m × Space m, surfaceFiberCount F (matrixMap N m p.1) s p.2
    ∂(ballProbability (Fin m × Fin N)).prod (ballProbability (Fin m))) = _
  rw [lintegral_prod _ hm.aemeasurable]
  have hin : Measurable (fun A : MatrixCoordinates N m =>
      ∫⁻ t, surfaceFiberCount F (matrixMap N m A) s t) := hm.lintegral_prod_right
  calc
    _ = ∫⁻ A : MatrixCoordinates N m, (offsetMass m)⁻¹ *
        (∫⁻ t, surfaceFiberCount F (matrixMap N m A) s t)
        ∂ballProbability (Fin m × Fin N) := by
      apply lintegral_congr_ae
      filter_upwards [ballProbability_ae_mem (Fin m × Fin N)] with A hA
      apply ballProbability_lintegral_of_zero
      intro t ht
      have hn : ‖matrixMap N m A‖ ≤ 1 := (matrixMap_norm_le A).trans
        (by exact (show ‖A‖ < 1 from by simpa only [Metric.mem_ball,dist_zero_right] using hA).le)
      exact surfaceFiberCount_zero_outside F _ hn s hball t ht
    _ = (offsetMass m)⁻¹ * (ENNReal.ofReal κ * Measure.euclideanHausdorffMeasure m s) := by
      rw [lintegral_const_mul _ hin,chart_full_offset_average hdim F hF c s hs hsub κ havg]
    _ = _ := (mul_assoc _ _ _).symm

end MultilinearRotationalCurvature.Crofton
