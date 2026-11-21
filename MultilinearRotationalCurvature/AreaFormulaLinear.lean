/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaMetric
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! Regularization of a rectangular linear map's singular metric. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature.AreaFormula

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordinateScale {r : ℕ} (a : Fin r → ℝ) : Euclidean r →L[ℝ] Euclidean r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => a i • PiLp.proj 2 (fun _ : Fin r => ℝ) i))

@[simp] theorem coordinateScale_apply {r : ℕ} (a : Fin r → ℝ) (x : Euclidean r) (i : Fin r) :
    coordinateScale a x i = a i * x i := rfl

theorem norm_le_of_coordinate_le {r : ℕ} (x y : Euclidean r)
    (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2)

theorem exists_norm_factor {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n) :
    ∃ (U : Euclidean r ≃ₗᵢ[ℝ] Euclidean r) (σ : Fin r → ℝ), (∀ i, 0 ≤ σ i) ∧
      ∀ x, ‖A x‖ = ‖coordinateScale σ (U x)‖ := by
  let T := A.toLinearMap
  let H := T.isSymmetric_adjoint_comp_self
  have hr : finrank ℝ (Euclidean r) = r := finrank_euclideanSpace_fin
  let U := (H.eigenvectorBasis hr).repr
  let σ : Fin r → ℝ := fun i => T.singularValues i.val
  refine ⟨U,σ,fun i => T.singularValues_nonneg i.val,?_⟩
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he (i : Fin r) : (U ((T.adjoint.comp T) x)) i = (σ i)^2 * (U x) i := by
    rw [T.sq_singularValues_fin hr i]
    exact H.eigenvectorBasis_apply_self_apply hr x i
  calc
    ‖A x‖^2 = inner ℝ x ((T.adjoint.comp T) x) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      exact (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (U x) (U ((T.adjoint.comp T) x)) := (U.inner_map_map _ _).symm
    _ = ∑ i, (σ i * (U x) i)^2 := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      simp only [Real.inner_apply]
      ring
    _ = ‖coordinateScale σ (U x)‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, coordinateScale_apply]

theorem normDet_eq_of_norm_eq {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n) (B : Euclidean r →L[ℝ] Euclidean r)
    (h : ∀ x, ‖A x‖ = ‖B x‖) : A.toLinearMap.normDet = B.toLinearMap.normDet := by
  apply (sq_eq_sq₀ A.toLinearMap.normDet_nonneg B.toLinearMap.normDet_nonneg).mp
  have he : A.adjoint.comp A = B.adjoint.comp B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, ← map_add, h, h, h]
  calc
    _ = (A.adjoint.comp A).det := A.normDet_sq
    _ = (B.adjoint.comp B).det := congrArg ContinuousLinearMap.det he
    _ = _ := B.normDet_sq.symm

/-- Regularization has an invertible source metric, dominates the original
metric, and its Jacobian converges to the original rectangular Jacobian. -/
theorem exists_regularized_metric {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n) :
    ∃ B : ℝ → Euclidean r →L[ℝ] Euclidean r,
      Continuous B ∧ (B 0).toLinearMap.normDet = A.toLinearMap.normDet ∧
      ∀ t, 0 < t → Function.Injective (B t) ∧
        (∀ x, ‖A x‖ ≤ ‖B t x‖) ∧ (∀ x, t * ‖x‖ ≤ ‖B t x‖) := by
  obtain ⟨U,σ,hσ,hA⟩ := exists_norm_factor A
  let B₀ := (coordinateScale σ).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  let B : ℝ → Euclidean r →L[ℝ] Euclidean r := fun t => B₀ + t • U.toContinuousLinearEquiv.toContinuousLinearMap
  have he (t : ℝ) (x : Euclidean r) : B t x = coordinateScale (fun i => σ i+t) (U x) := by
    ext i
    simp only [B,B₀, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, coordinateScale_apply]
    change σ i * U x i + t * U x i = (σ i+t) * U x i
    ring
  refine ⟨B,continuous_const.add (continuous_id.smul continuous_const),?_,?_⟩
  · change (B₀+0 • U.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap.normDet = _
    simp only [zero_smul, add_zero]
    exact (normDet_eq_of_norm_eq A B₀ hA).symm
  · intro t ht
    have hl (x : Euclidean r) : t * ‖x‖ ≤ ‖B t x‖ := by
      calc
        t * ‖x‖ = ‖t • U x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,U.norm_map]
        _ ≤ ‖B t x‖ := ?_
      rw [he]
      apply norm_le_of_coordinate_le
      intro i
      simp only [PiLp.smul_apply, smul_eq_mul, coordinateScale_apply, abs_mul,
        abs_of_nonneg ht.le, abs_of_nonneg (add_nonneg (hσ i) ht.le)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hσ i)) (abs_nonneg _)
    refine ⟨?_,?_,hl⟩
    · apply (B t).toLinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot.mpr
      intro x y hxy
      change B t x = B t y at hxy
      have hz : B t (x-y) = 0 := by rw [map_sub,hxy,sub_self]
      have hh := hl (x-y)
      rw [hz,norm_zero] at hh
      have : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    · intro x
      rw [hA,he]
      apply norm_le_of_coordinate_le
      intro i
      simp only [coordinateScale_apply,abs_mul, abs_of_nonneg (hσ i),
        abs_of_nonneg (add_nonneg (hσ i) ht.le)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht.le) (abs_nonneg _)

end MultilinearRotationalCurvature.AreaFormula
