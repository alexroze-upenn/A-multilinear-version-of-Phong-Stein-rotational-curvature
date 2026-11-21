/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.SurfaceArea
import MultilinearRotationalCurvature.BLSublevel
import Mathlib.Tactic.Module

/-! Pointwise linear geometry for the claim inside geometricBound. -/
noncomputable section
open Module MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- Normalization is unchanged by a positive scalar. -/
theorem normalize_pos_smul {n : ℕ} (w : Space n) {t : ℝ} (ht : 0 < t) :
    ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
  congr 1
  field_simp

/-- The manuscript's change of parameter; its denominator is at least one
on the chosen halfspace, so it preserves the open ε-ball. -/
theorem radial_halfspace_image_subset {r n : ℕ} (v : Space n)
    (A : Space r →L[ℝ] Space n) (hv : ‖v‖ = 1) (ε : ℝ) :
    angularMap (ContinuousLinearMap.id ℝ (Space n)) (perpDerivative v A) v ''
      {z | ‖z‖ < ε ∧ inner ℝ v (A z) ≤ 0} ⊆
    angularMap (ContinuousLinearMap.id ℝ (Space n)) A v '' Metric.ball 0 ε := by
  rintro _ ⟨z, ⟨hz, hhalf⟩, rfl⟩
  let t : ℝ := (1 - inner ℝ v (A z))⁻¹
  have hd : 0 < 1 - inner ℝ v (A z) := by linarith
  have ht : 0 < t := inv_pos.mpr hd
  have ht1 : t ≤ 1 := (inv_le_one₀ hd).mpr (by linarith)
  refine ⟨t • z, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht1).trans_lt hz
  · have hvec : v + A (t • z) = t • (v + perpDerivative v A z) := by
      have htd : t * (1 - inner ℝ v (A z)) = 1 := inv_mul_cancel₀ hd.ne'
      have hp : perpDerivative v A z = A z - inner ℝ v (A z) • v := by
        simp [perpDerivative, hv, sub_eq_add_neg]
      rw [hp]
      calc
        _ = (t * (1 - inner ℝ v (A z))) • v + t • A z := by
          rw [htd, one_smul, map_smul]
        _ = _ := by module
    simpa only [angularMap, ContinuousLinearMap.id_apply, hvec] using
      normalize_pos_smul (v + perpDerivative v A z) ht

/-- Singular norm coordinates for a rectangular map, including zero singular values. -/
theorem exists_rectangular_singular_coordinates {r n : ℕ}
    (C : Space r →L[ℝ] Space n) :
    ∃ U : Space r ≃ₗᵢ[ℝ] Space r,
      ∀ x, ‖C x‖ = ‖WithLp.toLp 2 (fun i : Fin r =>
        C.toLinearMap.singularValues i.val * (U x) i)‖ := by
  let T := C.toLinearMap
  let H := T.isSymmetric_adjoint_comp_self
  have hr : finrank ℝ (Space r) = r := finrank_euclideanSpace_fin
  let U := (H.eigenvectorBasis hr).repr
  refine ⟨U, ?_⟩
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he (i : Fin r) : (U ((T.adjoint.comp T) x)) i =
      (T.singularValues i.val)^2 * (U x) i := by
    rw [T.sq_singularValues_fin hr i]
    exact H.eigenvectorBasis_apply_self_apply hr x i
  calc
    ‖C x‖^2 = inner ℝ x ((T.adjoint.comp T) x) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      exact (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (U x) (U ((T.adjoint.comp T) x)) := (U.inner_map_map _ _).symm
    _ = ∑ i : Fin r, (T.singularValues i.val * (U x) i)^2 := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      simp only [Real.inner_apply]
      ring
    _ = ‖WithLp.toLp 2 (fun i : Fin r => T.singularValues i.val * (U x) i)‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Real.norm_eq_abs, sq_abs]

end MultilinearRotationalCurvature
