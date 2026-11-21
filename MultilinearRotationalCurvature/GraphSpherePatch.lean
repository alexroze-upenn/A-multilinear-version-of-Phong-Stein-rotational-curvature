/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphCoordinates
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Regular polynomial charts for a sphere-normalized graph. -/
noncomputable section
open Module
open scoped InnerProductSpace
namespace MultilinearRotationalCurvature

def spherePatch {n : ℕ} (a : Space n) (j : Fin n) (y : Space n) : Space n :=
  WithLp.toLp 2 (fun i => if i=j then ‖y‖^2-1 else y j*a i-y i*a j)

def spherePatchDerivative {n : ℕ} (a : Space n) (j : Fin n) (y : Space n) :
    Space n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => WithLp.toLp 2 (fun i =>
        if i=j then 2*inner ℝ y h else h j*a i-h i*a j)
      map_add' := by
        intro h k; ext i
        simp only [PiLp.add_apply, inner_add_right]
        split_ifs <;> ring
      map_smul' := by
        intro t h; ext i
        simp only [PiLp.smul_apply, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }

theorem hasFDerivAt_spherePatch {n : ℕ} (a : Space n) (j : Fin n) (y : Space n) :
    HasFDerivAt (spherePatch a j) (spherePatchDerivative a j y) y := by
  apply HasStrictFDerivAt.hasFDerivAt
  rw [hasStrictFDerivAt_piLp]
  intro i
  by_cases hi : i=j
  · subst i
    have h := ((hasStrictFDerivAt_norm_sq y).sub_const (1:ℝ))
    convert h using 1
    · funext z; simp [spherePatch]
    · ext z; simp [spherePatchDerivative]
  · have hj := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 y j
    have hi' := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 y i
    have h := (hj.mul_const (a i)).sub (hi'.mul_const (a j))
    convert h using 1
    · funext z; simp [spherePatch, hi]
    · ext z; simp [spherePatchDerivative, hi]; ring

/-- Each nonzero component of a gives a regular sphere/cross-product patch. -/
theorem spherePatchDerivative_injective {n : ℕ} (a : Space n) (j : Fin n)
    (y : Space n) (hy : ‖y‖=1) (hdir : a=‖a‖ • y) (hj : a j ≠ 0) :
    Function.Injective (spherePatchDerivative a j y) := by
  intro h k heq
  have hd (i : Fin n) := congrArg (fun z : Space n => z i) heq
  have hjy : y j ≠ 0 := by
    intro hz
    apply hj
    rw [hdir]
    simp [hz]
  have hrel (i : Fin n) : (h i-k i)*a j = (h j-k j)*a i := by
    by_cases hi : i=j
    · subst i; rfl
    · have hh := hd i
      simp [spherePatchDerivative, hi] at hh
      nlinarith
  have hvec : h-k = ((h j-k j)/y j) • y := by
    ext i
    have hr := hrel i
    have ha : ‖a‖ ≠ 0 := by
      intro hz; apply hj; rw [hdir]; simp [hz]
    rw [hdir] at hr
    simp only [PiLp.smul_apply, smul_eq_mul] at hr
    change h i-k i = ((h j-k j)/y j)*y i
    field_simp
    apply (mul_left_cancel₀ ha)
    linear_combination hr
  have hs : inner ℝ y (h-k)=0 := by
    have hh := hd j
    simp [spherePatchDerivative] at hh
    rw [inner_sub_right]
    linarith
  rw [hvec, real_inner_smul_right, real_inner_self_eq_norm_sq, hy] at hs
  have hzero : (h j-k j)/y j=0 := by nlinarith
  have : h-k=0 := by rw [hvec, hzero, zero_smul]
  exact sub_eq_zero.mp this

end MultilinearRotationalCurvature
