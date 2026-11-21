/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! Upper singular-value interlacing under an isometric restriction.
The proof uses the spectral theorem and a dimension argument, with no
external interlacing or min-max assumption. -/
noncomputable section
open Module
open scoped BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature
namespace SingularInterlacing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def singularBasis (T : E →ₗ[ℝ] F) : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem norm_sq_eq_sum (T : E →ₗ[ℝ] F) (x : E) :
    ‖T x‖^2 = ∑ j : Fin (finrank ℝ E),
      (T.singularValues j.val)^2 * ((singularBasis T).repr x j)^2 := by
  let b := singularBasis T
  have he (j : Fin (finrank ℝ E)) :
      b.repr ((T.adjoint.comp T) x) j = (T.singularValues j.val)^2 * b.repr x j := by
    rw [T.sq_singularValues_fin rfl j]
    exact T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x j
  calc
    ‖T x‖^2 = inner ℝ x ((T.adjoint.comp T) x) := by
      rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
      exact (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (b.repr x) (b.repr ((T.adjoint.comp T) x)) := (b.repr.inner_map_map _ _).symm
    _ = _ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [he]
      simp only [Real.inner_apply]
      ring

def initialCoordinates (k d : ℕ) : (Fin k → ℝ) →ₗ[ℝ] Space d where
  toFun v := WithLp.toLp 2 (fun j : Fin d => if h : j.val < k then v ⟨j.val,h⟩ else 0)
  map_add' := by intros; ext j; dsimp; split <;> simp_all
  map_smul' := by intros; ext j; dsimp; split <;> simp_all

/-- Lift coefficient vectors to the first k vectors of an orthonormal basis. -/
def initialLift {d k : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (_hk : k ≤ d) :
    (Fin k → ℝ) →ₗ[ℝ] E :=
  b.repr.symm.toLinearMap.comp (initialCoordinates k d)

omit [FiniteDimensional ℝ E] in
@[simp] theorem repr_initialLift {d k : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (hk : k ≤ d) (v : Fin k → ℝ) (j : Fin d) :
    b.repr (initialLift b hk v) j = if h : j.val < k then v ⟨j.val,h⟩ else 0 := by
  change b.repr (b.repr.symm (WithLp.toLp 2 _)) j = _
  rw [b.repr.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem initialLift_injective {d k : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (hk : k ≤ d) : Function.Injective (initialLift b hk) := by
  intro v w hvw
  funext j
  have h := congrArg (fun x => b.repr x (Fin.castLE hk j)) hvw
  simpa only [repr_initialLift,Fin.val_castLE,dite_eq_ite, j.isLt, dite_true] using h

/-- Every map from i+1 coordinates to i coordinates has a nonzero kernel vector. -/
theorem exists_nonzero_kernel (i : ℕ) (R : (Fin (i+1) → ℝ) →ₗ[ℝ] (Fin i → ℝ)) :
    ∃ v, R v = 0 ∧ v ≠ 0 := by
  have hn : ¬Function.Injective R := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi,Fintype.card_fin] at hd
    omega
  by_contra! hv
  apply hn
  intro a b hab
  have hz := hv (a-b) (by rw [map_sub,hab,sub_self])
  exact sub_eq_zero.mp hz

theorem lower_on_initial {d i : ℕ} (T : E →ₗ[ℝ] F) (hd : finrank ℝ E = d)
    (hi : i < d) (v : Fin (i+1) → ℝ) :
    (T.singularValues i)^2 * ‖initialLift
      (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd) (Nat.succ_le_of_lt hi) v‖^2 ≤
      ‖T (initialLift (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd)
        (Nat.succ_le_of_lt hi) v)‖^2 := by
  subst d
  let b := singularBasis T
  let u := initialLift b (Nat.succ_le_of_lt hi) v
  change (T.singularValues i)^2 * ‖u‖^2 ≤ ‖T u‖^2
  rw [norm_sq_eq_sum]
  nth_rw 1 [← b.repr.norm_map u]
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (T.singularValues i)^2 * ‖b.repr u j‖^2 ≤
    (T.singularValues j.val)^2 * (b.repr u j)^2
  rw [Real.norm_eq_abs,sq_abs]
  by_cases hj : j.val < i+1
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (T.singularValues_nonneg i)
      (T.singularValues_antitone (by omega : j.val ≤ i)) 2
  · have hz : b.repr u j = 0 := by simp [u,repr_initialLift,hj]
    rw [hz]; simp

theorem upper_on_tail (T : E →ₗ[ℝ] F) (i : ℕ) (x : E)
    (hx : ∀ j : Fin (finrank ℝ E), j.val < i → (singularBasis T).repr x j = 0) :
    ‖T x‖^2 ≤ (T.singularValues i)^2 * ‖x‖^2 := by
  rw [norm_sq_eq_sum]
  rw [← (singularBasis T).repr.norm_map x]
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Real.norm_eq_abs,sq_abs]
  by_cases hj : j.val < i
  · rw [hx j hj]; simp
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (T.singularValues_nonneg j.val)
      (T.singularValues_antitone (by omega : i ≤ j.val)) 2

end SingularInterlacing
/-- Upper singular-value interlacing under an isometric restriction.
All indices, including the zero-padded tail, are covered. -/
theorem singularValues_isometric_restriction_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r n : ℕ} (T : E →L[ℝ] Space n) (I : Space r →ₗᵢ[ℝ] E) (i : ℕ) :
    (T.comp I.toContinuousLinearMap).toLinearMap.singularValues i ≤
      T.toLinearMap.singularValues i := by
  classical
  let A := T.toLinearMap
  let B := (T.comp I.toContinuousLinearMap).toLinearMap
  by_cases hi : r ≤ i
  · have hz : B.singularValues i = 0 := B.singularValues_of_finrank_le (by
      simpa only [finrank_euclideanSpace_fin] using hi)
    change B.singularValues i ≤ A.singularValues i
    rw [hz]
    exact A.singularValues_nonneg i
  have hi' : i < r := by omega
  have hdim : finrank ℝ (Space r) = r := finrank_euclideanSpace_fin
  let b := B.isSymmetric_adjoint_comp_self.eigenvectorBasis hdim
  let J := SingularInterlacing.initialLift b (Nat.succ_le_of_lt hi')
  let a := SingularInterlacing.singularBasis A
  have hri : r ≤ finrank ℝ E := by
    simpa only [finrank_euclideanSpace_fin] using
      LinearMap.finrank_le_finrank_of_injective (f := I.toLinearMap) I.injective
  have hiD : i ≤ finrank ℝ E := (Nat.le_of_lt hi').trans hri
  let Q : E →ₗ[ℝ] (Fin i → ℝ) :=
    { toFun := fun x j => a.repr x ⟨j.val,lt_of_lt_of_le j.isLt hiD⟩
      map_add' := by intro x y; funext j; rw [map_add]; rfl
      map_smul' := by intro c x; funext j; rw [map_smul]; rfl }
  let R := Q.comp (I.toLinearMap.comp J)
  obtain ⟨v,hv,hvne⟩ := SingularInterlacing.exists_nonzero_kernel i R
  let u := J v
  have hune : u ≠ 0 := by
    intro hu
    apply hvne
    apply SingularInterlacing.initialLift_injective b (Nat.succ_le_of_lt hi')
    simpa only [map_zero] using hu
  have htail : ∀ j : Fin (finrank ℝ E), j.val < i → a.repr (I u) j = 0 := by
    intro j hj
    have hh := congrFun hv ⟨j.val,hj⟩
    change a.repr (I u) ⟨j.val,_⟩ = 0 at hh
    exact hh
  have hl := SingularInterlacing.lower_on_initial B hdim hi' v
  have hu := SingularInterlacing.upper_on_tail A i (I u) htail
  change (B.singularValues i)^2 * ‖u‖^2 ≤ ‖T (I u)‖^2 at hl
  change ‖T (I u)‖^2 ≤ (A.singularValues i)^2 * ‖I u‖^2 at hu
  rw [I.norm_map] at hu
  have hpos : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hune)
  have hs : (B.singularValues i)^2 ≤ (A.singularValues i)^2 := by
    nlinarith [hl.trans hu]
  exact le_of_sq_le_sq hs (A.singularValues_nonneg i)

end MultilinearRotationalCurvature
