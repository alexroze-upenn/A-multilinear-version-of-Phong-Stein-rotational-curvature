/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaimApplication

/-! The pointwise quotient estimate used in geometricBound. Quotients are
extended by zero when the denominator vanishes, as defined in the statement. -/
noncomputable section
open Module MeasureTheory
open scoped ENNReal BigOperators
namespace MultilinearRotationalCurvature

theorem normDet_eq_truncated_products {r n : ℕ} (T : Space r →L[ℝ] Space n) :
    T.toLinearMap.normDet =
      (∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val)) *
      ∏ i : Fin r, max 1 (T.toLinearMap.singularValues i.val) := by
  rw [LinearMap.normDet_eq_prod_singularValues, finrank_euclideanSpace_fin,
    ← Fin.prod_univ_eq_prod_range, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : T.toLinearMap.singularValues i.val ≤ 1
  · simp [min_eq_right h, max_eq_left h]
  · simp [min_eq_left (le_of_not_ge h), max_eq_right (le_of_not_ge h)]

/-- The lower area claim implies the ratio bound, including Ω=0 and Ω=∞. -/
theorem jacobian_quotient_bound {r n : ℕ} (T : Space r →L[ℝ] Space n)
    (Ω : ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    (hΩ : ENNReal.ofReal (c * ∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val)) ≤ Ω) :
    ENNReal.ofReal T.toLinearMap.normDet / Ω ≤
      ENNReal.ofReal (c⁻¹ * ∏ i : Fin r, max 1 (T.toLinearMap.singularValues i.val)) := by
  let a : ℝ := ∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val)
  let b : ℝ := ∏ i : Fin r, max 1 (T.toLinearMap.singularValues i.val)
  have ha : 0 ≤ a := Finset.prod_nonneg (fun i _ => le_min zero_le_one (T.toLinearMap.singularValues_nonneg _))
  have hb : 0 < b := Finset.prod_pos (fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hcb : 0 < c⁻¹*b := mul_pos (inv_pos.mpr hc) hb
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr hcb).ne')).mpr
  calc
    _ = ENNReal.ofReal (c*a) * ENNReal.ofReal (c⁻¹*b) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hc.le ha), normDet_eq_truncated_products]
      congr 1
      dsimp [a, b]
      field_simp
    _ ≤ Ω * ENNReal.ofReal (c⁻¹*b) := mul_le_mul' hΩ le_rfl
    _ = _ := mul_comm _ _

/-- Vanishing Ω forces the numerator to vanish; the zero extension does not
hide a positive Jacobian divided by zero. -/
theorem jacobian_eq_zero_of_area_eq_zero {r n : ℕ} (T : Space r →L[ℝ] Space n)
    {c : ℝ} (hc : 0 < c)
    (hΩ : ENNReal.ofReal (c * ∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val)) ≤ 0) :
    T.toLinearMap.normDet = 0 := by
  have ha : 0 ≤ ∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val) :=
    Finset.prod_nonneg (fun i _ => le_min zero_le_one (T.toLinearMap.singularValues_nonneg _))
  have hz : c * (∏ i : Fin r, min 1 (T.toLinearMap.singularValues i.val)) = 0 := by
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp hΩ)) (mul_nonneg hc.le ha)
  rw [normDet_eq_truncated_products, (mul_eq_zero.mp hz).resolve_left hc.ne', zero_mul]

end MultilinearRotationalCurvature
