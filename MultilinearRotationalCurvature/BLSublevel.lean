/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Anisotropic affine sublevel bounds in independent row coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace MultilinearRotationalCurvature

/-- Euclidean volume of a coordinate rectangle, including dimension zero. -/
theorem volume_coordinate_box {r : ℕ} (a b : Fin r → ℝ) :
    volume {y : Space r | ∀ j, y j ∈ Icc (a j) (b j)} =
      ∏ j, ENNReal.ofReal (b j - a j) := by
  have hm := (PiLp.volume_preserving_ofLp (Fin r)).measure_preimage
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  simpa only [Set.preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def,
    ← forall_and, Real.volume_Icc_pi] using hm

/-- Intersecting two coordinate bounds costs twice the smaller radius in
each independent direction. The bound also applies to nonmeasurable sets. -/
theorem volume_affine_coordinate_bound {r : ℕ}
    (A : Space r ≃L[ℝ] Space r) (s : Set (Space r))
    (v M δ : Fin r → ℝ)
    (hM : ∀ x ∈ s, ∀ j, |A x j| ≤ M j)
    (hδ : ∀ x ∈ s, ∀ j, |v j + A x j| ≤ δ j) :
    volume s ≤ ENNReal.ofReal |A.symm.toLinearEquiv.toLinearMap.det| *
      ∏ j, ENNReal.ofReal (2 * min (M j) (δ j)) := by
  classical
  let c : Fin r → ℝ := fun j => if M j ≤ δ j then 0 else -v j
  let w : Fin r → ℝ := fun j => min (M j) (δ j)
  have hs : s ⊆ A ⁻¹' {y | ∀ j, y j ∈ Icc (c j - w j) (c j + w j)} := by
    intro x hx j
    by_cases hj : M j ≤ δ j
    · simpa [c, w, hj, min_eq_left hj] using abs_le.mp (hM x hx j)
    · have hh := abs_le.mp (hδ x hx j)
      simp only [c, w, ite_eq_right hj, min_eq_right (le_of_not_ge hj), mem_Icc]
      constructor <;> linarith [hh.1, hh.2]
  calc
    volume s ≤ volume (A ⁻¹' {y | ∀ j, y j ∈ Icc (c j - w j) (c j + w j)}) :=
      measure_mono hs
    _ = ENNReal.ofReal |A.symm.toLinearEquiv.toLinearMap.det| *
        ∏ j, ENNReal.ofReal (2 * min (M j) (δ j)) := by
      rw [Measure.addHaar_preimage_continuousLinearEquiv, volume_coordinate_box]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      dsimp [w]
      ring

/-- Anisotropic affine sublevel estimate in independent row coordinates.
`A` is the invertible map formed from the selected rows of `B`. The bound
holds for arbitrary affine offsets and singular-value vectors. -/
theorem anisotropic_affine_sublevel {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (v : Space n)
    (A : Space r ≃L[ℝ] Space r) (pivot : Fin r → Fin n)
    (hrow : ∀ x j, A x j = B x (pivot j))
    (ε t : ℝ) (lam : Fin n → ℝ) :
    volume {x : Space r | ‖x‖ ≤ ε ∧
      ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))‖ ≤ Real.exp t} ≤
      ENNReal.ofReal |A.symm.toLinearEquiv.toLinearMap.det| *
        ∏ j, ENNReal.ofReal
          (2 * min (‖A.toContinuousLinearMap‖ * ε) (Real.exp (t - lam (pivot j)))) := by
  apply volume_affine_coordinate_bound A _ (fun j => v (pivot j))
    (fun _ => ‖A.toContinuousLinearMap‖ * ε)
    (fun j => Real.exp (t - lam (pivot j)))
  · intro x hx j
    calc
      |A x j| ≤ ‖A x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A x) j
      _ ≤ ‖A.toContinuousLinearMap‖ * ‖x‖ := A.toContinuousLinearMap.le_opNorm x
      _ ≤ ‖A.toContinuousLinearMap‖ * ε := mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)
  · intro x hx j
    rw [hrow]
    have hc := (PiLp.norm_apply_le
      (WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))) (pivot j)).trans hx.2
    have hb : Real.exp (lam (pivot j)) * |v (pivot j) + B x (pivot j)| ≤ Real.exp t := by
      simpa only [Real.norm_eq_abs, PiLp.toLp_apply, abs_mul,
        abs_of_pos (Real.exp_pos _)] using hc
    rw [Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hb)

/-- The bounded-radius factor can be pulled out uniformly in the sublevel
threshold and all singular values. -/
theorem min_le_max_mul_min_one (M δ : ℝ) (hδ : 0 ≤ δ) :
    min M δ ≤ max 1 M * min 1 δ := by
  by_cases h : δ ≤ 1
  · rw [min_eq_right h]
    exact (min_le_right M δ).trans (le_mul_of_one_le_left hδ (le_max_left _ _))
  · rw [min_eq_left (le_of_not_ge h), mul_one]
    exact (min_le_left M δ).trans (le_max_right _ _)

/-- The product-of-truncated-exponentials form used in layer cake. The
constant is explicit and independent of `t`, `lam`, and the affine offset. -/
theorem anisotropic_affine_sublevel_normalized {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (v : Space n)
    (A : Space r ≃L[ℝ] Space r) (pivot : Fin r → Fin n)
    (hrow : ∀ x j, A x j = B x (pivot j))
    (ε t : ℝ) (lam : Fin n → ℝ) :
    volume {x : Space r | ‖x‖ ≤ ε ∧
      ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))‖ ≤ Real.exp t} ≤
      (ENNReal.ofReal |A.symm.toLinearEquiv.toLinearMap.det| *
        ENNReal.ofReal (2 * max 1 (‖A.toContinuousLinearMap‖ * ε)) ^ r) *
        ∏ j, ENNReal.ofReal (min 1 (Real.exp (t - lam (pivot j)))) := by
  refine (anisotropic_affine_sublevel B v A pivot hrow ε t lam).trans ?_
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  calc
    (∏ j : Fin r, ENNReal.ofReal
        (2 * min (‖A.toContinuousLinearMap‖ * ε) (Real.exp (t - lam (pivot j))))) ≤
        ∏ j : Fin r, ENNReal.ofReal
          ((2 * max 1 (‖A.toContinuousLinearMap‖ * ε)) *
            min 1 (Real.exp (t - lam (pivot j)))) := by
      apply Finset.prod_le_prod
      intro j _
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 2 * (max 1 (‖A.toContinuousLinearMap‖ * ε) *
            min 1 (Real.exp (t - lam (pivot j)))) :=
          mul_le_mul_of_nonneg_left
            (min_le_max_mul_min_one _ _ (Real.exp_pos _).le) (by norm_num)
        _ = _ := by ring
    _ = _ := by
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤
        2 * max 1 (‖A.toContinuousLinearMap‖ * ε)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A finite positive real constant, uniform in the affine offset, threshold,
and all singular values. The selected independent rows and radius are fixed. -/
theorem anisotropic_affine_sublevel_exists_constant {r n : ℕ}
    (B : Space r →L[ℝ] Space n)
    (A : Space r ≃L[ℝ] Space r) (pivot : Fin r → Fin n)
    (hrow : ∀ x j, A x j = B x (pivot j)) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space n) (t : ℝ) (lam : Fin n → ℝ),
      volume {x : Space r | ‖x‖ ≤ ε ∧
        ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))‖ ≤ Real.exp t} ≤
        ENNReal.ofReal C *
          ∏ j, ENNReal.ofReal (min 1 (Real.exp (t - lam (pivot j)))) := by
  let d := |A.symm.toLinearEquiv.toLinearMap.det|
  let b := 2 * max 1 (‖A.toContinuousLinearMap‖ * ε)
  have hd : 0 < d := abs_pos.mpr (LinearEquiv.isUnit_det' A.symm.toLinearEquiv).ne_zero
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨d * b ^ r, mul_pos hd (pow_pos hb _), ?_⟩
  intro v t lam
  simpa only [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_pow hb.le]
    using anisotropic_affine_sublevel_normalized B v A pivot hrow ε t lam

end MultilinearRotationalCurvature
