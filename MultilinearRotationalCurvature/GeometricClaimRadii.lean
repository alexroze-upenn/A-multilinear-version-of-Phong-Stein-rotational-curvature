/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaimBox

/-! Quantitative box sizes in singular coordinates. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature

def geometricRadius (r : ℕ) (ε : ℝ) : ℝ := min ε 1 / (2 * ((r:ℝ)+1))

theorem geometricRadius_bounds (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < geometricRadius r ε ∧ (r:ℝ) * geometricRadius r ε < ε ∧
      (r:ℝ) * geometricRadius r ε ≤ 1 := by
  have hd : 0 < 2*((r:ℝ)+1) := by positivity
  have hp : 0 < geometricRadius r ε := div_pos (lt_min hε zero_lt_one) hd
  have hm : geometricRadius r ε * (2*((r:ℝ)+1)) = min ε 1 :=
    div_mul_cancel₀ _ hd.ne'
  exact ⟨hp, by nlinarith [min_le_left ε 1], by nlinarith [min_le_right ε 1]⟩

def singularRadius {r : ℕ} (ρ : ℝ) (τ : Fin r → ℝ) (i : Fin r) : ℝ :=
  ρ / max 1 (τ i)

theorem singularRadius_bounds {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (τ : Fin r → ℝ) (_hτ : ∀ i, 0 ≤ τ i) (i : Fin r) :
    0 < singularRadius ρ τ i ∧ singularRadius ρ τ i ≤ ρ ∧
      τ i * singularRadius ρ τ i ≤ ρ := by
  have hm : 0 < max 1 (τ i) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨div_pos hρ hm, (div_le_iff₀ hm).mpr ?_, ?_⟩
  · exact le_mul_of_one_le_right hρ.le (le_max_left _ _)
  · calc
      _ ≤ max 1 (τ i) * singularRadius ρ τ i :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hρ.le hm.le)
      _ = _ := mul_div_cancel₀ _ hm.ne'

/-- These radii fit in the ε-ball and keep the image under C in the unit ball. -/
theorem singularBox_norm_bounds {r n : ℕ} (C : Space r →L[ℝ] Space n)
    (U : Space r ≃ₗᵢ[ℝ] Space r) (τ : Fin r → ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hcoord : ∀ z, ‖C z‖ = ‖WithLp.toLp 2 (fun i => τ i * (U z) i)‖)
    {ε : ℝ} (hε : 0 < ε) (z : Space r)
    (hz : z ∈ singularBox U (singularRadius (geometricRadius r ε) τ)) :
    ‖z‖ < ε ∧ ‖C z‖ ≤ 1 := by
  obtain ⟨hρ, hρε, hρ1⟩ := geometricRadius_bounds r hε
  have hnorm : ‖z‖ ≤ (r:ℝ) * geometricRadius r ε := by
    calc
      _ = ‖U z‖ := (U.norm_map z).symm
      _ ≤ ∑ i, |(U z) i| := euclidean_norm_le_sum_abs _
      _ ≤ ∑ _ : Fin r, geometricRadius r ε := by
        apply Finset.sum_le_sum
        intro i _
        exact (hz i).trans (singularRadius_bounds hρ τ hτ i).2.1
      _ = _ := by simp
  refine ⟨hnorm.trans_lt hρε, ?_⟩
  calc
    _ = ‖WithLp.toLp 2 (fun i => τ i * (U z) i)‖ := hcoord z
    _ ≤ ∑ i, |τ i * (U z) i| := euclidean_norm_le_sum_abs _
    _ ≤ ∑ _ : Fin r, geometricRadius r ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hτ i)]
      exact (mul_le_mul_of_nonneg_left (hz i) (hτ i)).trans
        (singularRadius_bounds hρ τ hτ i).2.2
    _ ≤ 1 := by simpa using hρ1

/-- Cancellation of singular values against the box radii, with no division by τ. -/
theorem singularRadius_product {r : ℕ} (ρ : ℝ) (τ : Fin r → ℝ)
    (_hτ : ∀ i, 0 ≤ τ i) :
    (∏ i, τ i) * (∏ i, 2 * singularRadius ρ τ i) =
      (2*ρ)^r * ∏ i, min 1 (τ i) := by
  have hi (i : Fin r) : τ i * (2 * singularRadius ρ τ i) = (2*ρ) * min 1 (τ i) := by
    unfold singularRadius
    by_cases h : τ i ≤ 1
    · rw [max_eq_left h, min_eq_right h, div_one]
      ring
    · rw [max_eq_right (le_of_not_ge h), min_eq_left (le_of_not_ge h)]
      have hτ0 : τ i ≠ 0 := ne_of_gt (lt_trans zero_lt_one (lt_of_not_ge h))
      field_simp [hτ0]
  rw [← Finset.prod_mul_distrib]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib]
  simp

end MultilinearRotationalCurvature
