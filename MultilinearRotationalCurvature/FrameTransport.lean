/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Continuous transport of orthonormal tangent directions by reflections.
This implements the persistence of the directions chosen at the base point. -/
noncomputable section
set_option maxHeartbeats 2000000
open Module
open scoped InnerProductSpace Topology
namespace MultilinearRotationalCurvature

theorem reflection_bisector {n : ℕ} (u v : Space n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : u + v ≠ 0) :
    (Submodule.span ℝ {u + v}).reflection u = v := by
  have hn : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hs)
  have hnorm : ‖u + v‖ ^ 2 = 2 * (1 + inner ℝ u v) := by
    rw [norm_add_sq_real, hu, hv]
    ring
  have hin : inner ℝ (u + v) u = 1 + inner ℝ u v := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hu, real_inner_comm v u]
    norm_num
  have hc : (2 : ℝ) * (inner ℝ (u + v) u / ‖u + v‖ ^ 2) = 1 := by
    rw [hin]
    field_simp [hn]
    nlinarith [hnorm]
  rw [Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul]
  have hc' : inner ℝ (u + v) u / ‖u + v‖ ^ 2 +
      inner ℝ (u + v) u / ‖u + v‖ ^ 2 = 1 := by linarith [hc]
  rw [← add_smul, hc', one_smul]
  abel

def transportedFrame {n r : ℕ} (u v : Space n) (U : Space r →ₗᵢ[ℝ] Space n) :
    Space r →ₗᵢ[ℝ] Space n :=
  (Submodule.span ℝ {u + v}).reflection.toLinearIsometry.comp
    ((LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp U)

theorem transportedFrame_tangent {n r : ℕ} (u v : Space n)
    (U : Space r →ₗᵢ[ℝ] Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : u + v ≠ 0) (hU : ∀ z, inner ℝ u (U z) = 0) (z : Space r) :
    inner ℝ v (transportedFrame u v U z) = 0 := by
  have h := (Submodule.span ℝ {u + v}).reflection.inner_map_map u (-(U z))
  rw [reflection_bisector u v hu hv hs] at h
  simpa [transportedFrame, inner_neg_right, hU z] using h

theorem transportedFrame_self {n r : ℕ} (u : Space n)
    (U : Space r →ₗᵢ[ℝ] Space n) (hU : ∀ z, inner ℝ u (U z) = 0) :
    transportedFrame u u U = U := by
  apply LinearIsometry.ext
  intro z
  have hz : -(U z) ∈ (Submodule.span ℝ {u + u})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [inner_add_left, inner_neg_right, hU z]
  exact (Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hz).trans (neg_neg _)

/-- Rank-one formula makes the continuity of reflections explicit. -/
theorem reflection_operator_formula {n : ℕ} (w : Space n) :
    (Submodule.span ℝ {w}).reflection.toContinuousLinearEquiv.toContinuousLinearMap =
      (2 : ℝ) • ((‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).smulRight w) -
        ContinuousLinearMap.id ℝ (Space n) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Submodule.reflection_singleton_apply, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_smul,
    two_smul, div_eq_mul_inv]
  module

theorem continuousAt_reflection_operator {n : ℕ} (w : Space n) (hw : w ≠ 0) :
    ContinuousAt (fun v : Space n =>
      (Submodule.span ℝ {v}).reflection.toContinuousLinearEquiv.toContinuousLinearMap) w := by
  simp_rw [reflection_operator_formula]
  have hi : Continuous (fun v : Space n => (innerSL ℝ v : Space n →L[ℝ] ℝ)) :=
    (innerSL ℝ : Space n →L[ℝ] (Space n →L[ℝ] ℝ)).continuous
  have hp : Continuous (fun v : Space n => ((innerSL ℝ v : Space n →L[ℝ] ℝ), v)) :=
    hi.prodMk continuous_id
  have hb : Continuous (fun z : (Space n →L[ℝ] ℝ) × Space n => z.1.smulRight z.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Space n) (F := Space n)).continuous
  have hbil : Continuous (fun v : Space n => (innerSL ℝ v).smulRight v) := hb.comp hp
  have hi2 : ContinuousAt (fun v : Space n => (‖v‖ ^ 2)⁻¹) w :=
    (continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
  have hm : ContinuousAt (fun v : Space n =>
      (‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).smulRight v) w := hi2.smul hbil.continuousAt
  have h2 : ContinuousAt (fun v : Space n =>
      (2 : ℝ) • ((‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).smulRight v)) w := by
    convert (continuousAt_const (y := (2 : ℝ))).smul hm using 1
  exact h2.sub continuousAt_const

theorem continuousAt_transportedFrame {n r : ℕ} (u v : Space n)
    (U : Space r →ₗᵢ[ℝ] Space n) (hs : u + v ≠ 0) :
    ContinuousAt (fun w => (transportedFrame u w U).toContinuousLinearMap) v := by
  have hr := (continuousAt_reflection_operator (u + v) hs).comp
    (continuousAt_const.add continuousAt_id)
  convert hr.clm_comp (continuousAt_const (y :=
    ((LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp U).toContinuousLinearMap)) using 1
  funext w
  apply ContinuousLinearMap.ext
  intro z
  rfl

end MultilinearRotationalCurvature
