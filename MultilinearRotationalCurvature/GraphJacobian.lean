/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphCoordinates
import MultilinearRotationalCurvature.External.Interlacing

/-! The linear Jacobian of a graph and its bound for subspace restrictions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module
open scoped BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

@[simp] theorem graphPair_inner {N n : ℕ} (x x' : Space N) (y y' : Space n) :
    inner ℝ (graphPair x y) (graphPair x' y') = inner ℝ x x'+inner ℝ y y' := by
  simp [PiLp.inner_apply, graphPair, Fin.sum_univ_add]

def graphLinear {N n : ℕ} (S : E →ₗᵢ[ℝ] Space N) (C : E →L[ℝ] Space n) :
    E →ₗ[ℝ] Space (N+n) where
  toFun u := graphPair (S u) (C u)
  map_add' := by intros; simp [map_add]
  map_smul' := by intros; simp [map_smul]

/-- The graph Jacobian is the product of sqrt(1+σ²), proved by its Gram determinant. -/
theorem graphLinear_normDet {N n : ℕ} (S : E →ₗᵢ[ℝ] Space N) (C : E →L[ℝ] Space n) :
    (graphLinear S C).normDet = ∏ i : Fin (finrank ℝ E),
      Real.sqrt (1+C.toLinearMap.singularValues i.val ^ 2) := by
  let T := C.toLinearMap
  let H := T.isSymmetric_adjoint_comp_self
  let b := H.eigenvectorBasis rfl
  have hg : Matrix.gram ℝ (fun i => graphLinear S C (b i)) =
      Matrix.diagonal (fun i : Fin (finrank ℝ E) => 1+T.singularValues i.val^2) := by
    ext i j
    change inner ℝ (graphPair (S (b i)) (C (b i))) (graphPair (S (b j)) (C (b j))) = _
    rw [graphPair_inner, S.inner_map_map]
    have hadj : inner ℝ (C (b i)) (C (b j)) =
        inner ℝ (b i) ((T.adjoint.comp T) (b j)) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rfl
    rw [hadj, H.apply_eigenvectorBasis rfl j, inner_smul_right]
    rw [b.inner_eq_ite]
    by_cases hij : i=j
    · subst j
      simp [T.sq_singularValues_fin rfl]
    · simp [hij, Matrix.diagonal_apply_ne]
  have hsq := (graphLinear S C).normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq, hg, Matrix.det_diagonal] at hsq
  apply (sq_eq_sq₀ (graphLinear S C).normDet_nonneg (Finset.prod_nonneg
    (fun _ _ => Real.sqrt_nonneg _))).mp
  rw [hsq, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.sq_sqrt (by positivity)).symm

theorem max_one_le_sqrt_one_add_sq (t : ℝ) : max 1 t ≤ Real.sqrt (1+t^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  have hp := Real.sqrt_nonneg (1+t^2)
  by_cases ht : t ≤ 1
  · rw [max_eq_left ht]
    nlinarith [sq_nonneg t]
  · rw [max_eq_right (le_of_not_ge ht)]
    nlinarith

/-- The product of truncated singular values on ANY isometric subspace is
bounded by the full graph Jacobian. -/
theorem restricted_singular_product_le_graph {N n r : ℕ}
    (S : E →ₗᵢ[ℝ] Space N) (C : E →L[ℝ] Space n) (I : Space r →ₗᵢ[ℝ] E) :
    (∏ i : Fin r, max 1 ((C.comp I.toContinuousLinearMap).toLinearMap.singularValues i.val)) ≤
      (graphLinear S C).normDet := by
  have hr : r ≤ finrank ℝ E := by
    simpa only [finrank_euclideanSpace_fin] using
      LinearMap.finrank_le_finrank_of_injective I.injective
  rw [graphLinear_normDet]
  calc
    _ ≤ ∏ i : Fin r, max 1 (C.toLinearMap.singularValues i.val) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact le_trans zero_le_one (le_max_left _ _)
      · intro i _
        exact max_le_max_left 1 (External.singularValues_isometric_restriction_le C I i.val)
    _ ≤ ∏ i : Fin (finrank ℝ E), max 1 (C.toLinearMap.singularValues i.val) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => max 1 (C.toLinearMap.singularValues i)) r,
        Fin.prod_univ_eq_prod_range (fun i => max 1 (C.toLinearMap.singularValues i)) (finrank ℝ E)]
      apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hr)
      · intro i _; exact le_trans zero_le_one (le_max_left _ _)
      · intro i _ _; exact le_max_left _ _
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro i _; exact le_trans zero_le_one (le_max_left _ _)
      · intro i _; exact max_one_le_sqrt_one_add_sq _

end MultilinearRotationalCurvature
