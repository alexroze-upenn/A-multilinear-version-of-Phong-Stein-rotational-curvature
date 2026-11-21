/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaimArea
import MultilinearRotationalCurvature.GeometricClaimRadii

/-! The lower-bound claim inside the proof of geometricBound. -/
noncomputable section
open Module MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- An explicit positive constant depending only on the domain dimension and ε. -/
def geometricClaimConstant (r : ℕ) (ε : ℝ) : ℝ :=
  (2 * geometricRadius r ε)^r / (2 * (2:ℝ)^(r+1))

theorem geometricClaimConstant_pos (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < geometricClaimConstant r ε := by
  have hρ := (geometricRadius_bounds r hε).1
  unfold geometricClaimConstant
  positivity

/-- The quantitative claim for the normalized affine data v,A. No full-rank
hypothesis is imposed: zero singular values give a zero right-hand side. -/
theorem geometric_lower_claim {r n : ℕ} (v : Space n)
    (A : Space r →L[ℝ] Space n) (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (geometricClaimConstant r ε *
      ∏ i : Fin r, min 1 ((perpDerivative v A).toLinearMap.singularValues i.val)) ≤
        blOmega (ContinuousLinearMap.id ℝ (Space n)) v A ε := by
  classical
  let C := perpDerivative v A
  let τ : Fin r → ℝ := fun i => C.toLinearMap.singularValues i.val
  have hτ (i : Fin r) : 0 ≤ τ i := C.toLinearMap.singularValues_nonneg i.val
  by_cases hC : Function.Injective C
  · obtain ⟨U, hcoord⟩ := exists_rectangular_singular_coordinates C
    let ρ := geometricRadius r ε
    let δ := singularRadius ρ τ
    let S := singularBox U δ
    let φ := (innerSL ℝ v).comp A
    let H := S ∩ {z | φ z ≤ 0}
    have hρ : 0 < ρ := (geometricRadius_bounds r hε).1
    have hδ (i : Fin r) : 0 < δ i := (singularRadius_bounds hρ τ hτ i).1
    have hS : MeasurableSet S := singularBox_measurable U δ
    have hH : MeasurableSet H := hS.inter (isClosed_le φ.continuous continuous_const).measurableSet
    have hb (z : Space r) (hz : z ∈ H) : ‖z‖ < ε ∧ ‖C z‖ ≤ 1 :=
      singularBox_norm_bounds C U τ hτ hcoord hε z hz.1
    have ha := radial_halfspace_area_lower v A hv hC ε H hH
      (fun z hz => (hb z hz).1) (fun z hz => hz.2) (fun z hz => (hb z hz).2)
    have hh : volume S ≤ 2 * volume H := singularBox_half_volume U δ φ
    let Q := C.toLinearMap.normDet
    let B : ℝ := ∏ i, 2 * δ i
    let k := Q / (2:ℝ)^(r+1)
    have hk : 0 ≤ k := div_nonneg C.toLinearMap.normDet_nonneg (by positivity)
    have hprod : Q * B = (2*ρ)^r * ∏ i, min 1 (τ i) := by
      dsimp [Q, B]
      rw [LinearMap.normDet_eq_prod_singularValues, finrank_euclideanSpace_fin,
        ← Fin.prod_univ_eq_prod_range]
      exact singularRadius_product ρ τ hτ
    have heq : k * B / 2 = geometricClaimConstant r ε * ∏ i, min 1 (τ i) := by
      dsimp [k, geometricClaimConstant]
      calc
        _ = (Q*B) / (2*(2:ℝ)^(r+1)) := by ring
        _ = _ := by rw [hprod]; dsimp [ρ]; ring
    have hleft : ENNReal.ofReal (geometricClaimConstant r ε * ∏ i, min 1 (τ i)) =
        (ENNReal.ofReal k * volume S) / 2 := by
      rw [← heq, ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_mul hk]
      have hvol : ENNReal.ofReal B = volume S := by
        rw [singularBox_volume]
        exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (mul_pos zero_lt_two (hδ i)).le)
      rw [hvol]
      norm_num
    change ENNReal.ofReal (geometricClaimConstant r ε * ∏ i, min 1 (τ i)) ≤ _
    rw [hleft]
    apply (ENNReal.div_le_iff (by norm_num) (by simp)).mpr
    calc
      ENNReal.ofReal k * volume S ≤ ENNReal.ofReal k * (2 * volume H) := mul_le_mul' le_rfl hh
      _ = (ENNReal.ofReal k * volume H) * 2 := by ring
      _ ≤ _ := mul_le_mul' ha le_rfl
  · have hz : ∃ i : Fin r, τ i = 0 := by
      by_contra! h
      apply hC
      apply C.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mpr
      intro i hi
      have hir : i < r := by simpa only [finrank_euclideanSpace_fin] using hi
      exact lt_of_le_of_ne (hτ ⟨i, hir⟩) (h ⟨i, hir⟩).symm
    obtain ⟨i, hi⟩ := hz
    have hp : ∏ j, min 1 (τ j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    change ENNReal.ofReal (geometricClaimConstant r ε * ∏ i, min 1 (τ i)) ≤ _
    rw [hp, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

end MultilinearRotationalCurvature
