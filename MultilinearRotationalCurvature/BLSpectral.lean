/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLLayercake

/-! Singular coordinates and determinant normalization for the BL kernel. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators
namespace MultilinearRotationalCurvature

/-- Spectral coordinates for the norm of an invertible operator. Left
orthogonal factors disappear because only the image norm is used. -/
theorem exists_singular_norm_coordinates {n : ℕ} (W : Space n ≃L[ℝ] Space n) :
    ∃ (U : Space n ≃ₗᵢ[ℝ] Space n) (σ : Fin n → ℝ),
      (∀ i, 0 < σ i) ∧ Antitone σ ∧
      |W.toLinearEquiv.toLinearMap.det| = ∏ i, σ i ∧
      ∀ x, ‖W x‖ = ‖WithLp.toLp 2 (fun i => σ i * (U x) i)‖ := by
  let T := W.toLinearEquiv.toLinearMap
  let H := T.isSymmetric_adjoint_comp_self
  have hn : finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let U := (H.eigenvectorBasis hn).repr
  let σ : Fin n → ℝ := fun i => T.singularValues i.val
  have hpos (i : Fin n) : 0 < σ i :=
    (T.injective_iff_forall_lt_finrank_singularValues_pos.mp W.injective) i.val (by simp [hn])
  refine ⟨U, σ, hpos, ?_, ?_, ?_⟩
  · intro i j hij
    exact T.singularValues_antitone hij
  · rw [← Real.norm_eq_abs, ← LinearMap.normDet_eq_norm_det,
      LinearMap.normDet_eq_prod_singularValues, hn, ← Fin.prod_univ_eq_prod_range]
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he (i : Fin n) : (U ((T.adjoint.comp T) x)) i =
        (σ i)^2 * (U x) i := by
      rw [T.sq_singularValues_fin hn i]
      exact H.eigenvectorBasis_apply_self_apply hn x i
    calc
      ‖W x‖^2 = inner ℝ x ((T.adjoint.comp T) x) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        exact (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (U x) (U ((T.adjoint.comp T) x)) := by
        exact (U.inner_map_map _ _).symm
      _ = ∑ i : Fin n, (σ i * (U x) i)^2 := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [he]
        simp only [Real.inner_apply]
        ring
      _ = ‖WithLp.toLp 2 (fun i => σ i * (U x) i)‖^2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Real.norm_eq_abs, sq_abs]

/-- Determinant scale and determinant-one logarithmic singular coordinates.
The zero-dimensional case is included. -/
theorem exists_normalized_singular_coordinates {n : ℕ} (W : Space n ≃L[ℝ] Space n) :
    ∃ (U : Space n ≃ₗᵢ[ℝ] Space n) (lam : Fin n → ℝ) (s : ℝ),
      0 < s ∧ Antitone lam ∧ (∑ i, lam i) = 0 ∧
      |W.toLinearEquiv.toLinearMap.det| = s^n ∧
      ∀ x, ‖W x‖ = s * ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (U x) i)‖ := by
  obtain ⟨U, σ, hpos, hanti, hdet, hnorm⟩ := exists_singular_norm_coordinates W
  let M : ℝ := (∑ i, Real.log (σ i)) / n
  let lam : Fin n → ℝ := fun i => Real.log (σ i) - M
  let s := Real.exp M
  have hmean : (n : ℝ)*M = ∑ i, Real.log (σ i) := by
    by_cases hn : n = 0
    · subst n; simp [M]
    · dsimp [M]
      exact mul_div_cancel₀ _ (by exact_mod_cast hn)
  have hsum : (∑ i, lam i) = 0 := by
    simp only [lam, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hmean]
    ring
  refine ⟨U, lam, s, Real.exp_pos _, ?_, hsum, ?_, ?_⟩
  · intro i j hij
    exact sub_le_sub_right (Real.log_le_log (hpos j) (hanti hij)) M
  · rw [hdet]
    change (∏ i, σ i) = Real.exp M ^ n
    rw [← Real.exp_nat_mul, hmean, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    exact (Real.exp_log (hpos i)).symm
  · intro x
    rw [hnorm]
    have he : WithLp.toLp 2 (fun i => σ i * (U x) i) =
        s • WithLp.toLp 2 (fun i => Real.exp (lam i) * (U x) i) := by
      ext i
      change σ i * (U x) i = Real.exp M * (Real.exp (Real.log (σ i) - M) * (U x) i)
      rw [← mul_assoc, ← Real.exp_add]
      have hh : M + (Real.log (σ i) - M) = Real.log (σ i) := by ring
      rw [hh, Real.exp_log (hpos i)]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The singular norm identity directly in the affine-kernel interface. -/
theorem normalized_affine_kernel {n : ℕ} (W : Space n ≃L[ℝ] Space n) :
    ∃ (U : Space n ≃ₗᵢ[ℝ] Space n) (lam : Fin n → ℝ) (s : ℝ),
      0 < s ∧ Antitone lam ∧ (∑ i, lam i) = 0 ∧
      |W.toLinearEquiv.toLinearMap.det| = s^n ∧
      ∀ (r : ℕ) (v : Space n) (B : Space r →L[ℝ] Space n) (d : ℝ) (x : Space r),
        ‖W (v+B x)‖ ^ (-d) = s ^ (-d) *
          (anisotropicAffineNorm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp B)
            (U v) lam x) ^ (-d) := by
  obtain ⟨U, lam, s, hs, ha, hsum, hdet, hnorm⟩ := exists_normalized_singular_coordinates W
  refine ⟨U, lam, s, hs, ha, hsum, hdet, ?_⟩
  intro r v B d x
  rw [hnorm, Real.mul_rpow hs.le (norm_nonneg _)]
  congr 2
  simp only [anisotropicAffineNorm, map_add, ContinuousLinearMap.comp_apply]
  rfl

/-- With determinant normalized, no scalar factor remains. -/
theorem determinant_one_singular_coordinates {n : ℕ}
    (W : Space n ≃L[ℝ] Space n) (hW : |W.toLinearEquiv.toLinearMap.det| = 1) :
    ∃ (U : Space n ≃ₗᵢ[ℝ] Space n) (lam : Fin n → ℝ),
      Antitone lam ∧ (∑ i, lam i) = 0 ∧
      ∀ x, ‖W x‖ = ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (U x) i)‖ := by
  by_cases hn : n = 0
  · subst n
    refine ⟨LinearIsometryEquiv.refl ℝ (Space 0), fun i => Fin.elim0 i, ?_, by simp, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro x
      congr 1
      exact Subsingleton.elim _ _
  · obtain ⟨U, lam, s, hs, ha, hsum, hdet, hnorm⟩ := exists_normalized_singular_coordinates W
    have hpow : s^n = 1 := hdet.symm.trans hW
    have hlog := congrArg Real.log hpow
    rw [Real.log_pow, Real.log_one] at hlog
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hslog : Real.log s = 0 := (mul_eq_zero.mp hlog).resolve_left hn'
    have hsone : s = 1 := by
      have hh := congrArg Real.exp hslog
      simpa only [Real.exp_log hs, Real.exp_zero] using hh
    exact ⟨U, lam, ha, hsum, fun x => by simpa only [hsone, one_mul] using hnorm x⟩

/-- Left orthogonal factors do not affect any inverse-power kernel. -/
theorem orthogonal_kernel_invariant {r n : ℕ}
    (V : Space n ≃ₗᵢ[ℝ] Space n) (W : Space n →L[ℝ] Space n)
    (B : Space r →L[ℝ] Space n) (v : Space n) (d : ℝ) (x : Space r) :
    ‖V (W (v+B x))‖ ^ (-d) = ‖W (v+B x)‖ ^ (-d) := by rw [V.norm_map]

end MultilinearRotationalCurvature
