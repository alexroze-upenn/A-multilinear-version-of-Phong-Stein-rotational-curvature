/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.IntegralBound

/-! Degree-uniform versions of the geometric bounds. Uniformity in the
polynomial coefficients supplies uniformity in the x-parameter of a fiber. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature

theorem normalized_graph_area_bound_degree {N q m n : ℕ} (hdim : q+m=N) (D : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Fin q → MvPolynomial (Fin N) ℝ)
      (F : Fin n → MvPolynomial (Fin N) ℝ), graphDegreeBudget P F ≤ D →
      ∀ W : Space n →L[ℝ] Space n,
      Measure.euclideanHausdorffMeasure m
        (scaledNormalizedGraph W (polynomialSystem F) '' normalizedGraphDomain P F W) ≤
          ENNReal.ofReal C := by
  obtain ⟨c, hc, hvol⟩ := algebraic_volume_bound_codim (N+n) (q+n) m (by omega)
  let B : ℕ := D ^ (q+n)
  refine ⟨(n:ℝ)*c*(B:ℝ)+1, by positivity, ?_⟩
  intro P F hD W
  have hB (j : Fin n) : degreeProduct (graphPatchPolynomials P F W j) ≤ B := by
    calc
      _ ≤ ∏ _ : Fin (q+n), D :=
        Finset.prod_le_prod (fun i _ => (graphPatch_degree_bound P F W j i).trans hD)
      _ = _ := by simp [B]
  calc
    _ ≤ Measure.euclideanHausdorffMeasure m
        (⋃ j : Fin n, regularZeroSet (polynomialSystem (graphPatchPolynomials P F W j)) ∩
          Metric.ball 0 1) := measure_mono (scaledNormalizedGraph_cover P F W)
    _ ≤ ∑' j : Fin n, Measure.euclideanHausdorffMeasure m
        (regularZeroSet (polynomialSystem (graphPatchPolynomials P F W j)) ∩
          Metric.ball 0 1) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin n, ENNReal.ofReal (c*(B:ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact (hvol _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hB j) hc.le))
    _ = ENNReal.ofReal ((n:ℝ)*c*(B:ℝ)) := by
      simp [tsum_fintype, ENNReal.ofReal_mul, hc.le, Nat.cast_nonneg, mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem normalized_graph_jacobian_integral_bound_degree {N q m n : ℕ}
    (hdim : q+m=N) (D : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Fin q → MvPolynomial (Fin N) ℝ)
      (F : Fin n → MvPolynomial (Fin N) ℝ), graphDegreeBudget P F ≤ D →
      ∀ W : Space n →L[ℝ] Space n,
      (∫⁻ x in normalizedGraphDomain P F W,
        ENNReal.ofReal (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, harea⟩ := normalized_graph_area_bound_degree hdim D
  refine ⟨(2:ℝ)^m*c, by positivity, ?_⟩
  intro P F hD W
  have hU : IsOpen {x | W (polynomialSystem F x) ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage
      (W.continuous.comp (polynomialSystem_contDiff F).continuous)
  rw [normalizedGraphDomain, External.regular_level_graph_area hdim _ (polynomialSystem_contDiff P)
    _ _ hU (geometricNormalizedMap_contDiffOn F W), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (harea P F hD W)

theorem geometricBound_lintegral_degree {N q m n r : ℕ}
    (hdim : q+m=N) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Fin q → MvPolynomial (Fin N) ℝ)
      (F : Fin n → MvPolynomial (Fin N) ℝ), graphDegreeBudget P F ≤ D →
      ∀ (W : Space n ≃L[ℝ] Space n)
      (A : Set (Space N)) (E : Space N → (Space r →ₗᵢ[ℝ] Space N)),
      MeasurableSet A → A ⊆ normalizedGraphDomain P F W.toContinuousLinearMap →
      (∀ x ∈ A, ∀ z, E x z ∈ regularTangent (polynomialSystem P) x) →
      (∫⁻ x in A, ENNReal.ofReal
        (geometricIntegrand (polynomialSystem F) W.toContinuousLinearMap E ε x)
          ∂Measure.euclideanHausdorffMeasure m) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, hgraph⟩ := normalized_graph_jacobian_integral_bound_degree hdim D
  let a := (geometricClaimConstant r ε)⁻¹
  have ha : 0 < a := inv_pos.mpr (geometricClaimConstant_pos r hε)
  refine ⟨a * c, mul_pos ha hc, ?_⟩
  intro P F hD W A E hA hsub hE
  calc
    _ ≤ ∫⁻ x in A, ENNReal.ofReal a * ENNReal.ofReal
        (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W.toContinuousLinearMap (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m := by
      apply setLIntegral_mono' hA
      intro x hx
      rw [← ENNReal.ofReal_mul ha.le]
      exact ENNReal.ofReal_le_ofReal (geometricIntegrand_le_graph _ _ _ E x
        ((polynomialSystem_contDiff F).differentiable (by norm_num)).differentiableAt
        (hsub hx).2 (hE x hx) hε)
    _ = ENNReal.ofReal a * ∫⁻ x in A, ENNReal.ofReal
        (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W.toContinuousLinearMap (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal c :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (hgraph P F hD W.toContinuousLinearMap))
    _ = _ := (ENNReal.ofReal_mul ha.le).symm

end MultilinearRotationalCurvature
