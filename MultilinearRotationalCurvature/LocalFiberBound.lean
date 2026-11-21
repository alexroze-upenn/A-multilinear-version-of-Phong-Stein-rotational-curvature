/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.FiberModel
import MultilinearRotationalCurvature.LocalParameters
import MultilinearRotationalCurvature.UniformIntegral

/-! The uniform integral bound on translated, localized incidence fibers. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace MultilinearRotationalCurvature

def translatedLocalFiber {n : ℕ} (π : Space n × Space n → ℝ)
    (x₀ c x : Space n) (R : ℝ) : Set (Space n) :=
  {u | c+u ∈ regularFiber π x ∧ dist (x,c+u) (x₀,c) < R}

theorem translatedLocalFiber_measurable {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (x₀ c x : Space n) (R : ℝ) :
    MeasurableSet (translatedLocalFiber π x₀ c x R) := by
  exact ((regularFiber_measurable hπ x).preimage
    (continuous_const.add continuous_id).measurable).inter
      (isOpen_lt ((continuous_const.prodMk (continuous_const.add continuous_id)).dist
        continuous_const) continuous_const).measurableSet

/-- Steps 1 and 2 of the local proof: one radius and one geometric constant work
for every outer parameter, determinant-one map, and bounded numerator. -/
theorem LocalBaseData.translated_integral_bound {n m : ℕ}
    {π : Fin m → Space n × Space n → ℝ} {x₀ : Space n}
    {y₀ : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x₀ y₀ q) (hn : 0 < n)
    (hpoly : ∀ k, IsPolynomial (π k)) (h : LocalHypotheses π x₀ y₀ q) :
    ∃ R C K : ℝ, 0 < R ∧ 0 < C ∧ 0 < K ∧
      ∀ (x : Space n) (W : Space n ≃L[ℝ] Space n),
      |W.toLinearEquiv.toLinearMap.det| = 1 →
      ∀ (ρ : Fin m → Space n → ℝ) (M : Fin m → ℝ≥0),
      (∀ k u, u ∈ translatedLocalFiber (π k) x₀ (y₀ k) x R →
        0 ≤ ρ k u ∧ ρ k u ≤ M k) →
      (∏ k, (∫⁻ u in translatedLocalFiber (π k) x₀ (y₀ k) x R,
        ENNReal.ofReal (ρ k u / ‖W (xNormal (π k) x (y₀ k+u))‖ ^ (D.r k+1))
        ∂Measure.euclideanHausdorffMeasure (n-1)) ^ localBLExponent π x₀ y₀ q k) ≤
        ENNReal.ofReal (C*K) * ∏ k, (ENNReal.ofReal (M k)) ^ localBLExponent π x₀ y₀ q k := by
  classical
  obtain ⟨δ, C, hδ, hC, hgood⟩ := D.testing_radius hn hpoly h
  let R := min δ 1
  have hR : 0 < R := lt_min hδ zero_lt_one
  have hRδ : R ≤ δ := min_le_left _ _
  have hR1 : R ≤ 1 := min_le_right _ _
  choose P hP using fun k => polynomial_representation (hpoly k)
  obtain ⟨K, hK, hbound⟩ := integralBoundLemma_lintegral_degree
    (N := n) (q := 1) (m := n-1) (n := n) (by omega)
    D.r (fun k => fiberDegreeBudget (P k)) (localBLExponent π x₀ y₀ q)
    (localBLExponent_pos π x₀ y₀ q h.2.1) D.ε_pos
  refine ⟨R,C,K,hR,hC,hK,?_⟩
  intro x W hW ρ M hρ
  let A k := translatedLocalFiber (π k) x₀ (y₀ k) x R
  let E k u := localTangentFrame (π k) (x₀,y₀ k) (x,y₀ k+u) (D.frame k)
  have htuple (u : Fin m → Space n) (hu : ∀ k, u k ∈ A k) :
      LocalTupleGood D C (fun k => (x,y₀ k+u k)) :=
    hgood _ (fun k => (hu k).2.trans_le hRδ)
  have htangent (k : Fin m) (u : Space n) (hu : u ∈ A k) (v : Space (D.r k)) :
      E k u v ∈ (yDifferential (π k) x (y₀ k+u)).ker := by
    let z : Fin m → Space n × Space n := Function.update (fun j => (x₀,y₀ j)) k (x,y₀ k+u)
    have hz : ∀ j, dist (z j) (x₀,y₀ j) < δ := by
      intro j
      by_cases hj : j = k
      · subst j
        simpa [z] using hu.2.trans_le hRδ
      · simpa [z, Function.update_of_ne hj] using hδ
    simpa [z, E] using (hgood z hz).1 k v
  have hsub k : A k ⊆ normalizedGraphDomain
      (fun _ : Fin 1 => fiberPolynomial (P k) x (y₀ k))
      (fiberNormalPolynomials (P k) x (y₀ k)) W.toContinuousLinearMap := by
    intro u hu
    refine ⟨⟨mem_regularZeroSet_fiber (hpoly k) (P k) (hP k) x (y₀ k) u hu.1, ?_⟩, ?_⟩
    · change dist u 0 < 1
      have hd : dist (y₀ k+u) (y₀ k) ≤ dist (x,y₀ k+u) (x₀,y₀ k) := by rw [Prod.dist_eq]; exact le_max_right _ _
      have he : dist (y₀ k+u) (y₀ k) = dist u 0 := by
        simpa only [add_zero] using dist_add_left (y₀ k) u 0
      rw [he] at hd
      exact hd.trans_lt (hu.2.trans_le hR1)
    · change W (polynomialSystem (fiberNormalPolynomials (P k) x (y₀ k)) u) ≠ 0
      rw [fiberNormal_eq (P k) (hP k)]
      exact fun hz => hu.1.2.2 (W.injective (by simpa using hz))
  have he k u (hu : u ∈ A k) v : E k u v ∈ regularTangent
      (polynomialSystem (fun _ : Fin 1 => fiberPolynomial (P k) x (y₀ k))) u := by
    rw [regularTangent_fiber (hpoly k) (P k) (hP k)]
    exact htangent k u hu v
  have htest (u : Fin m → Space n) (hu : ∀ k, u k ∈ A k ∧ ρ k (u k) ≠ 0) :=
    (htuple u (fun k => (hu k).1)).2 W
  have hb := hbound
    (fun k _ => fiberPolynomial (P k) x (y₀ k))
    (fun k => fiberNormalPolynomials (P k) x (y₀ k))
    (fun k => fiberDegreeBudget_bound (P k) x (y₀ k)) W A E ρ M C
    (fun k => translatedLocalFiber_measurable (hpoly k) x₀ (y₀ k) x R)
    hsub he hρ hC.le ?_
  · simpa only [fiberNormal_eq (P _) (hP _), A] using hb
  · intro u hu
    have ht := htest u hu
    rw [hW] at ht
    simp_rw [fiberNormal_fderiv (P _) (hP _), fiberNormal_eq (P _) (hP _)]
    simpa only [localBLParameters, frameMixedMap, E] using ht

/-- The localized fiber estimate directly from the hypotheses of localTheorem.
The denominator exponent is the curvature dimension from the paper. -/
theorem local_fiber_integral_bound {n m : ℕ}
    (hn : 0 < n) (π : Fin m → Space n × Space n → ℝ) (x₀ : Space n)
    (y₀ : Fin m → Space n) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k)) (h : LocalHypotheses π x₀ y₀ q) :
    ∃ R C K : ℝ, 0 < R ∧ 0 < C ∧ 0 < K ∧
      ∀ (x : Space n) (W : Space n ≃L[ℝ] Space n),
      |W.toLinearEquiv.toLinearMap.det| = 1 →
      ∀ (ρ : Fin m → Space n → ℝ) (M : Fin m → ℝ≥0),
      (∀ k u, u ∈ translatedLocalFiber (π k) x₀ (y₀ k) x R →
        0 ≤ ρ k u ∧ ρ k u ≤ M k) →
      (∏ k, (∫⁻ u in translatedLocalFiber (π k) x₀ (y₀ k) x R,
        ENNReal.ofReal (ρ k u / ‖W (xNormal (π k) x (y₀ k+u))‖ ^
          curvatureDimension (π k) x₀ (y₀ k))
        ∂Measure.euclideanHausdorffMeasure (n-1)) ^ localBLExponent π x₀ y₀ q k) ≤
        ENNReal.ofReal (C*K) * ∏ k, (ENNReal.ofReal (M k)) ^ localBLExponent π x₀ y₀ q k := by
  obtain ⟨D⟩ := exists_localBaseData π x₀ y₀ q h
  simpa only [D.dimension] using D.translated_integral_bound hn hpoly h

end MultilinearRotationalCurvature
