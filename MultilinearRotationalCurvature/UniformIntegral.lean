/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.UniformGeometric

/-! The integral bound with one constant for all polynomial coefficients
under fixed degree bounds, as needed when the incidence parameter x varies. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace MultilinearRotationalCurvature

theorem integralBoundLemma_lintegral_degree {N q m n l : ℕ} (hdim : q + m = N)
    (r D : Fin l → ℕ)
    (p : Fin l → ℝ) (hp : ∀ k, 0 < p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀
      (P : Fin l → Fin q → MvPolynomial (Fin N) ℝ)
      (F : Fin l → Fin n → MvPolynomial (Fin N) ℝ),
      (∀ k, graphDegreeBudget (P k) (F k) ≤ D k) →
      ∀ (W : Space n ≃L[ℝ] Space n)
      (A : Fin l → Set (Space N))
      (E : (k : Fin l) → Space N → (Space (r k) →ₗᵢ[ℝ] Space N))
      (η : Fin l → Space N → ℝ) (M : Fin l → ℝ≥0) (C : ℝ),
      (∀ k, MeasurableSet (A k)) →
      (∀ k, A k ⊆ normalizedGraphDomain (P k) (F k) W.toContinuousLinearMap) →
      (∀ k, ∀ x ∈ A k, ∀ z, E k x z ∈ regularTangent (polynomialSystem (P k)) x) →
      (∀ k, ∀ x ∈ A k, 0 ≤ η k x ∧ η k x ≤ M k) →
      0 ≤ C →
      (∀ y : Fin l → Space N, (∀ k, y k ∈ A k ∧ η k (y k) ≠ 0) →
        1 ≤ C * ∏ k, (blQ W.toContinuousLinearMap (polynomialSystem (F k) (y k))
          ((fderiv ℝ (polynomialSystem (F k)) (y k)).comp (E k (y k)).toContinuousLinearMap) /
          (blOmega W.toContinuousLinearMap (polynomialSystem (F k) (y k))
            ((fderiv ℝ (polynomialSystem (F k)) (y k)).comp (E k (y k)).toContinuousLinearMap) ε).toReal) ^ p k) →
      (∏ k, (∫⁻ y in A k, ENNReal.ofReal
        (η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1))
          ∂Measure.euclideanHausdorffMeasure m) ^ p k) ≤
        ENNReal.ofReal (C * K) * ∏ k, (ENNReal.ofReal (M k)) ^ p k := by
  classical
  have hgeo (k : Fin l) := geometricBound_lintegral_degree (n := n) (r := r k) hdim (D k) hε
  choose c hc hgeo using hgeo
  let K : ℝ := ∏ k, (c k) ^ p k
  have hK : 0 < K := Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hc k) _)
  refine ⟨K, hK, ?_⟩
  intro P F hdegree W A E η M C hA hsub hE hη hC htest
  by_cases hempty : ∃ k, ∀ y ∈ A k, η k y = 0
  · obtain ⟨k, hk⟩ := hempty
    have hz : (∫⁻ y in A k, ENNReal.ofReal
        (η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1))
          ∂Measure.euclideanHausdorffMeasure m) = 0 := by
      calc
        _ = ∫⁻ y in A k, (0 : ℝ≥0∞) ∂Measure.euclideanHausdorffMeasure m := by
          apply setLIntegral_congr_fun (hA k)
          intro y hy
          simp [hk y hy]
        _ = 0 := by simp
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [hz, ENNReal.zero_rpow_of_pos (hp k)])]
    exact zero_le
  let B (k : Fin l) (y : Space N) :=
    (fderiv ℝ (polynomialSystem (F k)) y).comp (E k y).toContinuousLinearMap
  let Q (k : Fin l) (y : Space N) := blQ W.toContinuousLinearMap (polynomialSystem (F k) y) (B k y)
  let Ω (k : Fin l) (y : Space N) :=
    (blOmega W.toContinuousLinearMap (polynomialSystem (F k) y) (B k y) ε).toReal
  let active (k : Fin l) (y : Space N) := y ∈ A k ∧ η k y ≠ 0
  let ρ (k : Fin l) (y : Space N) : ℝ≥0∞ :=
    if active k y then ENNReal.ofReal (Ω k y / Q k y) else 0
  let f (k : Fin l) := (A k).indicator (fun y => ENNReal.ofReal
    (η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1)))
  let g (k : Fin l) := (A k).indicator (fun y => ENNReal.ofReal (M k) * ENNReal.ofReal
    (geometricIntegrand (polynomialSystem (F k)) W.toContinuousLinearMap (E k) ε y))
  have hnonempty : ∀ k, ∃ y, active k y := by
    intro k
    by_contra hn
    apply hempty
    refine ⟨k, ?_⟩
    intro y hy
    by_contra hnη
    exact hn ⟨y, hy, hnη⟩
  choose y₀ hy₀ using hnonempty
  have hratio (k : Fin l) (y : Space N) (hy : active k y) :
      Q k y / Ω k y ≠ 0 := by
    let z : Fin l → Space N := Function.update y₀ k y
    have hz : ∀ j, active j (z j) := by
      intro j
      by_cases hj : j = k
      · subst j
        simpa [z] using hy
      · simpa [z, Function.update_of_ne hj] using hy₀ j
    have ht : 1 ≤ C * ∏ j, (Q j (z j) / Ω j (z j)) ^ p j := htest z hz
    intro hzero
    have hz0 : (Q k (z k) / Ω k (z k)) ^ p k = 0 := by
      simp only [z, Function.update_self, hzero]
      exact Real.zero_rpow (hp k).ne'
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hz0, mul_zero] at ht
    norm_num at ht
  have hQ (k : Fin l) (y : Space N) (hy : active k y) : 0 < Q k y := by
    have hn : Q k y ≠ 0 := fun hz => hratio k y hy (by rw [hz, zero_div])
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) hn.symm
  have hΩ (k : Fin l) (y : Space N) (hy : active k y) : 0 < Ω k y := by
    have hn : Ω k y ≠ 0 := fun hz => hratio k y hy (by rw [hz, div_zero])
    exact lt_of_le_of_ne ENNReal.toReal_nonneg hn.symm
  have hfg (k : Fin l) (y : Space N) : f k y ≤ ρ k y * g k y := by
    by_cases hy : active k y
    · simp only [f, g, ρ, ite_eq_left hy, Set.indicator_of_mem hy.1]
      have hfac := integralBound_kernel_factorization (polynomialSystem (F k))
        W.toContinuousLinearMap (E k) ε y
        ((polynomialSystem_contDiff (F k)).differentiable (by norm_num)).differentiableAt
        ((hsub k hy.1).2) (hQ k y hy).ne' (hΩ k y hy).ne' (η k y)
      have hbound : η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1) ≤
          (Ω k y / Q k y) * ((M k : ℝ) *
            geometricIntegrand (polynomialSystem (F k)) W.toContinuousLinearMap (E k) ε y) := by
        apply hfac.le.trans
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hη k y hy.1).2 (geometricIntegrand_nonneg _ _ _ _ _))
          (div_pos (hΩ k y hy) (hQ k y hy)).le
      rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (div_pos (hΩ k y hy) (hQ k y hy)).le]
      exact ENNReal.ofReal_le_ofReal hbound
    · have hf : f k y = 0 := by
        by_cases ha : y ∈ A k
        · have hz : η k y = 0 := by
            by_contra hn
            exact hy ⟨ha, hn⟩
          simp [f, Set.indicator_of_mem ha, hz]
        · simp [f, Set.indicator_of_notMem ha]
      rw [hf]
      exact zero_le
  have hρ (y : Fin l → Space N) : ∏ k, ρ k (y k) ^ p k ≤ ENNReal.ofReal C := by
    by_cases hy : ∀ k, active k (y k)
    · have hi := integralBound_inverse_product (fun k => Q k (y k)) (fun k => Ω k (y k)) p
        (fun k => hQ k (y k) (hy k)) (fun k => hΩ k (y k) (hy k)) C (htest y hy)
      simp only [ρ, ite_eq_left (hy _)]
      have he : (∏ k, ENNReal.ofReal (Ω k (y k) / Q k (y k)) ^ p k) =
          ENNReal.ofReal (∏ k, (Ω k (y k) / Q k (y k)) ^ p k) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg
          (div_pos (hΩ k (y k) (hy k)) (hQ k (y k) (hy k))).le _)]
        apply Finset.prod_congr rfl
        intro k _
        exact ENNReal.ofReal_rpow_of_nonneg
          (div_pos (hΩ k (y k) (hy k)) (hQ k (y k) (hy k))).le (hp k).le
      rw [he]
      exact ENNReal.ofReal_le_ofReal hi
    · obtain ⟨k, hk⟩ := not_forall.mp hy
      have hz : ρ k (y k) ^ p k = 0 := by
        simp [ρ, hk, ENNReal.zero_rpow_of_pos (hp k)]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hz]
      exact zero_le
  have hg (k : Fin l) : (∫⁻ y, g k y ∂Measure.euclideanHausdorffMeasure m) ≤
      ENNReal.ofReal (M k) * ENNReal.ofReal (c k) := by
    rw [lintegral_indicator (hA k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hgeo k (P k) (F k) (hdegree k) W (A k) (E k) (hA k) (hsub k) (hE k))
  have hmain := prod_lintegral_le_of_pointwise_product
    (fun _ : Fin l => Measure.euclideanHausdorffMeasure m) f g ρ p hp
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top hfg hρ
  have hcprod : ∏ k, ENNReal.ofReal (c k) ^ p k = ENNReal.ofReal K := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (hc k).le _)]
    apply Finset.prod_congr rfl
    intro k _
    exact ENNReal.ofReal_rpow_of_nonneg (hc k).le (hp k).le
  calc
    _ = ∏ k, (∫⁻ y, f k y ∂Measure.euclideanHausdorffMeasure m) ^ p k := by
      simp only [f, lintegral_indicator (hA _)]
    _ ≤ ENNReal.ofReal C * ∏ k, (∫⁻ y, g k y ∂Measure.euclideanHausdorffMeasure m) ^ p k := hmain
    _ ≤ ENNReal.ofReal C * ∏ k, (ENNReal.ofReal (M k) * ENNReal.ofReal (c k)) ^ p k := by
      apply mul_le_mul' le_rfl
      exact Finset.prod_le_prod (fun k _ => ENNReal.rpow_le_rpow (hg k) (hp k).le)
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (hp _).le]
      rw [Finset.prod_mul_distrib, hcprod, ENNReal.ofReal_mul hC]
      ac_rfl



end MultilinearRotationalCurvature
