/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.SurfaceJacobian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Module MeasureTheory
open scoped Topology NNReal
namespace MultilinearRotationalCurvature

/-- Uniform separation of an affine plane from the origin. -/
theorem affine_norm_lower_bound {r n : ℕ} (a : Space n)
    (C : Space r →L[ℝ] Space n) (ha : a ∉ C.range) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ ‖a + C x‖ := by
  let S := C.range
  let δ := Metric.infDist a (S : Set (Space n))
  have hδ : 0 < δ := S.closed_of_finiteDimensional.notMem_iff_infDist_pos
    ⟨0, S.zero_mem⟩ |>.mp ha
  refine ⟨δ, hδ, fun x => ?_⟩
  have hm : -C x ∈ S := ⟨-x, by simp⟩
  simpa only [dist_eq_norm, sub_neg_eq_add] using Metric.infDist_le_dist_of_mem hm

/-- Global Lipschitz regularity, with a constant obtained from the affine
plane's distance from zero. This verifies the area formula's Lipschitz hypothesis. -/
theorem normalizedAffine_lipschitz {r n : ℕ} (a : Space n)
    (C : Space r →L[ℝ] Space n) (ha : a ∉ C.range) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y => ‖a + C y‖⁻¹ • (a + C y)) := by
  obtain ⟨δ, hδ, hlower⟩ := affine_norm_lower_bound a C ha
  have hx (x : Space r) : a + C x ≠ 0 := affine_normal_nonzero C a ha x
  let K : ℝ≥0 := Real.toNNReal (δ⁻¹ * ‖C‖)
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (hasFDerivAt_normalized_affine a C x (hx x)).differentiableAt) ?_⟩
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (fun y => ‖a + C y‖⁻¹ • (a + C y)) x‖ ≤ (K : ℝ)
  dsimp [K]
  rw [max_eq_left (mul_nonneg (inv_pos.mpr hδ).le (norm_nonneg C))]
  rw [(hasFDerivAt_normalized_affine a C x (hx x)).fderiv]
  exact (radialAffineDerivative_norm_le (a + C x) C).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlower x)) (norm_nonneg C))

/-- The affine-plane separation is preserved by an injective W. -/
theorem transformed_normal_not_mem {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range) : W v ∉ (W.comp B).range := by
  rintro ⟨x, hx⟩
  exact hv ⟨x, hW hx⟩

theorem angularMap_lipschitz {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range) :
    ∃ K : ℝ≥0, LipschitzWith K (angularMap W B v) := by
  have heq : angularMap W B v =
      (fun y => ‖W v + W.comp B y‖⁻¹ • (W v + W.comp B y)) := by
    funext y
    simp [angularMap, map_add]
  rw [heq]
  exact normalizedAffine_lipschitz (W v) (W.comp B) (transformed_normal_not_mem W v B hW hv)

/-- The inverse-power kernel in the surface-area identity. -/
def surfaceKernel {r n : ℕ} (W : Space n →L[ℝ] Space n) (v : Space n)
    (B : Space r →L[ℝ] Space n) (x : Space r) : ℝ :=
  (‖W (v + B x)‖ ^ (r + 1))⁻¹

theorem surfaceKernel_pos {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range) (x : Space r) :
    0 < surfaceKernel W v B x := by
  apply inv_pos.mpr
  apply pow_pos
  apply norm_pos_iff.mpr
  intro hz
  exact affine_normal_nonzero B v hv x (hW (by simpa using hz))

theorem surfaceKernel_continuous {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range) :
    Continuous (surfaceKernel W v B) := by
  apply ((W.continuous.comp (continuous_const.add B.continuous)).norm.pow (r + 1)).inv₀
  intro x
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  exact affine_normal_nonzero B v hv x (hW (by simpa using hz))

theorem surfaceKernel_integrableOn_ball {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range) (ε : ℝ) :
    IntegrableOn (surfaceKernel W v B) (Metric.ball 0 ε) := by
  exact ((surfaceKernel_continuous W v B hW hv).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Space r) ε)).mono_set Metric.ball_subset_closedBall

end MultilinearRotationalCurvature
