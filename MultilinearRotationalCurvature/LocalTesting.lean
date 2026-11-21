/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalFiberBound
import MultilinearRotationalCurvature.TestingWeights
import MultilinearRotationalCurvature.External.Gressman

/-! Localization, translation, and the global surface testing bound.
No use of Gressman's external sufficiency theorem is made here. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace MultilinearRotationalCurvature

/-- A supported numerator allows restriction to the local fiber, followed by
translation to the polynomial coordinates used by the integral bound. -/
theorem testing_integral_translate {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (ρ : Space n × Space n → ℝ)
    (x₀ c x : Space n) (R : ℝ) (d : ℕ) (W : Space n ≃L[ℝ] Space n)
    (hsupp : Function.support ρ ⊆ Metric.ball (x₀,c) R) :
    (∫⁻ y, ENNReal.ofReal (ρ (x,y) / ‖W (xNormal π x y)‖ ^ d)
      ∂normalizedFiberMeasure π x) =
    ∫⁻ u in translatedLocalFiber π x₀ c x R,
      ENNReal.ofReal (ρ (x,c+u) / ‖W (xNormal π x (c+u))‖ ^ d)
        ∂Measure.euclideanHausdorffMeasure (n-1) := by
  let t : Set (Space n) := {y | dist (x,y) (x₀,c) < R}
  have ht : MeasurableSet t :=
    (isOpen_lt ((continuous_const.prodMk continuous_id).dist continuous_const)
      continuous_const).measurableSet
  have hf : Function.support (fun y =>
      ENNReal.ofReal (ρ (x,y) / ‖W (xNormal π x y)‖ ^ d)) ⊆ t := by
    intro y hy
    apply hsupp
    intro hz
    apply hy
    simp only [hz, zero_div, ENNReal.ofReal_zero]
  change (∫⁻ y in regularFiber π x, ENNReal.ofReal
    (ρ (x,y) / ‖W (xNormal π x y)‖ ^ d) ∂Measure.euclideanHausdorffMeasure (n-1)) = _
  rw [setLIntegral_inter_eq_of_support_subset _ _ t ht _ hf,
    setLIntegral_translate c _ ((regularFiber_measurable hπ x).inter ht)]
  rfl

/-- The full testing integral vanishes when x is outside the projection of
its numerator's support ball. -/
theorem testing_integral_zero_outside {n : ℕ} (π ρ : Space n × Space n → ℝ)
    (x₀ c x : Space n) (R : ℝ) (d : ℕ) (W : Space n ≃L[ℝ] Space n)
    (hsupp : Function.support ρ ⊆ Metric.ball (x₀,c) R) (hx : R ≤ dist x x₀) :
    (∫⁻ y, ENNReal.ofReal (ρ (x,y) / ‖W (xNormal π x y)‖ ^ d)
      ∂normalizedFiberMeasure π x) = 0 := by
  have hz (y : Space n) : ρ (x,y) = 0 := by
    by_contra hn
    have hb := hsupp hn
    have hd : dist x x₀ ≤ dist (x,y) (x₀,c) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact (not_lt_of_ge (hx.trans hd)) hb
  simp only [hz, zero_div, ENNReal.ofReal_zero, lintegral_zero]

/-- Uniform global testing for any bounded nonnegative numerators supported
in the same sufficiently small neighborhoods as the local BL estimate. -/
theorem local_global_testing_bound {n m : ℕ}
    (hn : 0 < n) (π : Fin m → Space n × Space n → ℝ) (x₀ : Space n)
    (y₀ : Fin m → Space n) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k)) (h : LocalHypotheses π x₀ y₀ q) :
    ∃ R : ℝ, 0 < R ∧ ∀ (ρ : Fin m → Space n × Space n → ℝ)
      (M : Fin m → ℝ≥0),
      (∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ M k) →
      (∀ k, Function.support (ρ k) ⊆ Metric.ball (x₀,y₀ k) R) →
      ∃ A : ℝ≥0, ∀ (x : Space n) (W : Space n ≃L[ℝ] Space n),
      |W.toLinearEquiv.toLinearMap.det| = 1 →
      (∏ k, (∫⁻ y, ENNReal.ofReal
        (ρ k (x,y) / ‖W (xNormal (π k) x y)‖ ^ curvatureDimension (π k) x₀ (y₀ k))
        ∂normalizedFiberMeasure (π k) x) ^ localBLExponent π x₀ y₀ q k) ≤ A := by
  obtain ⟨R,C,K,hR,hC,hK,hbound⟩ := local_fiber_integral_bound hn π x₀ y₀ q hpoly h
  refine ⟨R,hR,?_⟩
  intro ρ M hρ hsupp
  let B : ℝ≥0∞ := ENNReal.ofReal (C*K) *
    ∏ k, (ENNReal.ofReal (M k)) ^ localBLExponent π x₀ y₀ q k
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.prod_ne_top
    intro k _
    exact ENNReal.rpow_ne_top_of_nonneg
      (localBLExponent_pos π x₀ y₀ q h.2.1 k).le ENNReal.ofReal_ne_top
  refine ⟨B.toNNReal, ?_⟩
  intro x W hW
  rw [ENNReal.coe_toNNReal hB]
  have hb := hbound x W hW (fun k u => ρ k (x,y₀ k+u)) M
    (fun k u _ => hρ k (x,y₀ k+u))
  simpa only [testing_integral_translate (hpoly _) (ρ _) x₀ (y₀ _) x R _ W (hsupp _)]
    using hb

/-- The actual Gressman testing density has the required bounded numerator.
This proves the testing condition; it does not invoke Gressman's theorem. -/
theorem local_surfaceTestingCondition {n m : ℕ}
    (hn : 0 < n) (π : Fin m → Space n × Space n → ℝ) (x₀ : Space n)
    (y₀ : Fin m → Space n) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k)) (h : LocalHypotheses π x₀ y₀ q) :
    ∃ R : ℝ, 0 < R ∧ ∀ η : Fin m → Space n × Space n → ℝ,
      (∀ k, Continuous (η k)) → (∀ k, HasCompactSupport (η k)) →
      (∀ k z, 0 ≤ η k z) →
      (∀ k, Function.support (η k) ⊆ Metric.ball (x₀,y₀ k) R) →
      surfaceTestingCondition π η (fun k => curvatureDimension (π k) x₀ (y₀ k)) q := by
  obtain ⟨R,hR,hbound⟩ := local_global_testing_bound hn π x₀ y₀ q hpoly h
  refine ⟨R,hR,?_⟩
  intro η hη hc hpos hsupp
  choose M hM using fun k => testingWeight_bound (hpoly k) (hη k) (hc k)
    (curvatureDimension (π k) x₀ (y₀ k))
  have hb := hbound
    (fun k => testingWeight (π k) (η k) (curvatureDimension (π k) x₀ (y₀ k))) M
    (fun k z => ⟨testingWeight_nonneg _ _ _ (hpos k) z, hM k z⟩)
    (fun k => (testingWeight_support_subset _ _ _).trans (hsupp k))
  simpa only [surfaceTestingCondition, testingWeight, localBLExponent] using hb

end MultilinearRotationalCurvature
