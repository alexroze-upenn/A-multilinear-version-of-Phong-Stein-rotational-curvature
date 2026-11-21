/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.SurfaceRegularity
import MultilinearRotationalCurvature.External.AreaFormula
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The manuscript's surface-area identity. The general area formula, radial
Jacobian, and all required hypotheses are proved in this project. -/
noncomputable section
open Module MeasureTheory
open scoped NNReal ENNReal Topology
namespace MultilinearRotationalCurvature

/-- Area of any measurable part of the radially projected affine plane. -/
theorem surface_area_image {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    (s : Set (Space r)) (hs : MeasurableSet s) :
    Measure.euclideanHausdorffMeasure r (angularMap W B v '' s) =
      ENNReal.ofReal (blQ W v B) * ∫⁻ x in s, ENNReal.ofReal (surfaceKernel W v B x) := by
  have hrn : r ≤ n := by
    simpa only [finrank_euclideanSpace_fin] using
      LinearMap.finrank_le_finrank_of_injective hB
  rw [External.euclidean_area_formula hrn (angularMap W B v)
    (angularMap_lipschitz W v B hW hv)
    ((angularMap_contDiff W v B hW hv).differentiable (by simp)) s hs
    (angularMap_injective W B v hW hB hv).injOn]
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal (blQ W v B) *
        ENNReal.ofReal (surfaceKernel W v B x) := by
      apply lintegral_congr
      intro x
      have hx : W (v + B x) ≠ 0 := by
        intro hz
        exact affine_normal_nonzero B v hv x (hW (by simpa using hz))
      rw [angularMap_jacobian W v B x hx, div_eq_mul_inv,
        ENNReal.ofReal_mul (blQ_pos W v B hW hB hv).le]
      rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Extended-real form, which also proves finiteness of Ω. -/
theorem blOmega_eq_ofReal_integral {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    (ε : ℝ) :
    blOmega W v B ε = ENNReal.ofReal
      (blQ W v B * ∫ x in Metric.ball 0 ε, surfaceKernel W v B x) := by
  rw [blOmega, surface_area_image W v B hW hB hv _ measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal
      (surfaceKernel_integrableOn_ball W v B hW hv ε)
      (Filter.Eventually.of_forall fun x => (surfaceKernel_pos W v B hW hv x).le),
    ENNReal.ofReal_mul (blQ_pos W v B hW hB hv).le]

/-- The surface-area identity Ω/Q = ∫ ‖W(v+Bx)‖⁻⁽ʳ⁺¹⁾. -/
theorem surface_area_identity {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    (ε : ℝ) :
    (blOmega W v B ε).toReal / blQ W v B =
      ∫ x in Metric.ball 0 ε, (‖W (v + B x)‖ ^ (r + 1))⁻¹ := by
  have hI : 0 ≤ ∫ x in Metric.ball 0 ε, surfaceKernel W v B x :=
    integral_nonneg (fun x => (surfaceKernel_pos W v B hW hv x).le)
  rw [blOmega_eq_ofReal_integral W v B hW hB hv,
    ENNReal.toReal_ofReal (mul_nonneg (blQ_pos W v B hW hB hv).le hI),
    mul_div_cancel_left₀ _ (blQ_pos W v B hW hB hv).ne']
  rfl

/-- The sphere boundary has zero parameter volume, including when r = 0. -/
theorem closedBall_ae_eq_ball {r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Metric.closedBall (0 : Space r) ε =ᵐ[volume] Metric.ball 0 ε := by
  apply ae_eq_set.mpr
  constructor
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume (0 : Space r) hε.ne'
  · simp [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall]

/-- Exact closed-ball version of the identity in IntegralEqualityClaim. -/
theorem surface_area_identity_closedBall {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    {ε : ℝ} (hε : 0 < ε) :
    (blOmega W v B ε).toReal / blQ W v B =
      ∫ x in Metric.closedBall 0 ε, (‖W (v + B x)‖ ^ (r + 1))⁻¹ := by
  rw [surface_area_identity W v B hW hB hv ε]
  exact setIntegral_congr_set (closedBall_ae_eq_ball hε).symm

/-- The area is finite; converting Ω to a real number loses no mass. -/
theorem blOmega_ne_top {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    (ε : ℝ) : blOmega W v B ε ≠ ⊤ := by
  rw [blOmega_eq_ofReal_integral W v B hW hB hv ε]
  exact ENNReal.ofReal_ne_top

/-- The inverse-power integral is strictly positive on every positive-radius ball. -/
theorem surfaceKernel_integral_pos {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hv : v ∉ B.range)
    {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ x in Metric.ball 0 ε, surfaceKernel W v B x := by
  apply (integral_pos_iff_support_of_nonneg
    (fun x => (surfaceKernel_pos W v B hW hv x).le)
    (surfaceKernel_integrableOn_ball W v B hW hv ε)).mpr
  have hs : Function.support (surfaceKernel W v B) = Set.univ := by
    ext x
    simp [Function.mem_support, (surfaceKernel_pos W v B hW hv x).ne']
  rw [hs, Measure.restrict_apply_univ]
  exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε)

/-- Both factors in the manuscript's ratio are strictly positive. -/
theorem blOmega_toReal_pos {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range)
    {ε : ℝ} (hε : 0 < ε) : 0 < (blOmega W v B ε).toReal := by
  have hp := mul_pos (blQ_pos W v B hW hB hv)
    (surfaceKernel_integral_pos W v B hW hv hε)
  rw [blOmega_eq_ofReal_integral W v B hW hB hv ε, ENNReal.toReal_ofReal hp.le]
  exact hp

end MultilinearRotationalCurvature
