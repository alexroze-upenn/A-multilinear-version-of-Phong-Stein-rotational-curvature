/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.External.ManifoldArea
import MultilinearRotationalCurvature.AngularFiniteness

/-! Analytic assembly of the uniform geometric integral bound. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- The regular locus is Borel: full derivative rank is an open condition. -/
theorem regularZeroSet_measurable {N q : ℕ} (P : Space N → Space q)
    (hP : ContDiff ℝ 1 P) : MeasurableSet (regularZeroSet P) := by
  have he (L : Space N →L[ℝ] Space q) :
      Function.Surjective L ↔ (q:Cardinal) ≤ L.toLinearMap.rank := by
    have hn : Function.Surjective L ↔ q ≤ finrank ℝ L.range := by
      constructor
      · intro h
        rw [LinearMap.range_eq_top.mpr h, finrank_top, finrank_euclideanSpace_fin]
      · intro h
        apply LinearMap.range_eq_top.mp
        apply Submodule.eq_top_of_finrank_eq
        apply le_antisymm (Submodule.finrank_le _)
        simpa only [finrank_euclideanSpace_fin] using h
    rw [hn]
    change q ≤ finrank ℝ L.range ↔ (q:Cardinal) ≤ Module.rank ℝ L.range
    rw [← Module.finrank_eq_rank]
    exact_mod_cast Iff.rfl
  have ho : IsOpen {L : Space N →L[ℝ] Space q | Function.Surjective L} := by
    convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Space N) (F := Space q) q using 1
    ext L
    exact he L
  change MeasurableSet ({x | P x=0} ∩ {x | Function.Surjective (fderiv ℝ P x)})
  exact (isClosed_eq hP.continuous continuous_const).measurableSet.inter
    (ho.preimage (hP.continuous_fderiv (by norm_num))).measurableSet

theorem geometricNormalizedMap_contDiffOn {N n : ℕ} (F : Fin n → MvPolynomial (Fin N) ℝ)
    (W : Space n →L[ℝ] Space n) :
    ContDiffOn ℝ 1 (geometricNormalizedMap W (polynomialSystem F))
      {x | W (polynomialSystem F x) ≠ 0} := by
  have hA : ContDiffOn ℝ 1 (fun x => W (polynomialSystem F x))
      {x | W (polynomialSystem F x) ≠ 0} :=
    (W.contDiff.comp (polynomialSystem_contDiff F)).contDiffOn
  exact ((hA.norm ℝ (fun _ hx => hx)).inv (fun _ hx => norm_ne_zero_iff.mpr hx)).smul hA

/-- The full graph Jacobian has a uniform integral bound, independent of W. -/
theorem normalized_graph_jacobian_integral_bound {N q m n : ℕ} (hdim : q+m=N)
    (P : Fin q → MvPolynomial (Fin N) ℝ) (F : Fin n → MvPolynomial (Fin N) ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ W : Space n →L[ℝ] Space n,
      (∫⁻ x in normalizedGraphDomain P F W,
        ENNReal.ofReal (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, harea⟩ := normalized_graph_area_bound hdim P F
  refine ⟨(2:ℝ)^m*c, by positivity, ?_⟩
  intro W
  have hU : IsOpen {x | W (polynomialSystem F x) ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage
      (W.continuous.comp (polynomialSystem_contDiff F).continuous)
  rw [normalizedGraphDomain, External.regular_level_graph_area hdim _ (polynomialSystem_contDiff P)
    _ _ hU (geometricNormalizedMap_contDiffOn F W), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (harea W)

/-- The author's zero extension is the ordinary real division convention. -/
def geometricIntegrand {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space N → (Space r →ₗᵢ[ℝ] Space N))
    (ε : ℝ) (x : Space N) : ℝ :=
  ((fderiv ℝ (geometricNormalizedMap W F) x).comp (E x).toContinuousLinearMap).toLinearMap.normDet /
    (blOmega W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ε).toReal

theorem geometricIntegrand_nonneg {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space N → (Space r →ₗᵢ[ℝ] Space N))
    (ε : ℝ) (x : Space N) : 0 ≤ geometricIntegrand F W E ε x :=
  div_nonneg (LinearMap.normDet_nonneg _) ENNReal.toReal_nonneg

theorem geometricIntegrand_zero_of_area_zero {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space N → (Space r →ₗᵢ[ℝ] Space N))
    (ε : ℝ) (x : Space N)
    (hΩ : blOmega W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ε=0) :
    geometricIntegrand F W E ε x=0 := by
  rw [geometricIntegrand, hΩ, ENNReal.toReal_zero, div_zero]

/-- The zero extension is compatible with the Jacobian: its numerator
vanishes at a vanishing Ω. -/
theorem geometricJacobian_zero_of_area_zero {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space r →ₗᵢ[ℝ] Space N)
    (x : Space N) (hF : DifferentiableAt ℝ F x) (hf : W (F x) ≠ 0)
    {ε : ℝ} (hε : 0<ε)
    (hΩ : blOmega W (F x) ((fderiv ℝ F x).comp E.toContinuousLinearMap) ε=0) :
    ((fderiv ℝ (geometricNormalizedMap W F) x).comp E.toContinuousLinearMap).toLinearMap.normDet=0 := by
  have h := geometricBound_lower_claim W F x hF hf E hε
  rw [hΩ] at h
  exact jacobian_eq_zero_of_area_eq_zero _ (geometricClaimConstant_pos r hε) h

/-- The injectivity condition guarantees that the real-valued
area in the denominator represents a finite Hausdorff measure. -/
theorem geometricOmega_ne_top {N n r : ℕ} (F : Space N → Space n)
    (W : Space n ≃L[ℝ] Space n) (E : Space r →ₗᵢ[ℝ] Space N)
    (x : Space N) (ε : ℝ)
    (hB : Function.Injective ((fderiv ℝ F x).comp E.toContinuousLinearMap)) :
    blOmega W.toContinuousLinearMap (F x) ((fderiv ℝ F x).comp E.toContinuousLinearMap) ε ≠ ⊤ :=
  blOmega_ne_top_of_injective W.toContinuousLinearMap (F x)
    ((fderiv ℝ F x).comp E.toContinuousLinearMap) W.injective hB ε

/-- Pointwise domination by the tangent graph Jacobian, independent of the
choice of E. Full-rank DF|E is not needed for this domination. -/
theorem geometricIntegrand_le_graph {N q n r : ℕ} (P : Space N → Space q)
    (F : Space N → Space n) (W : Space n →L[ℝ] Space n)
    (E : Space N → (Space r →ₗᵢ[ℝ] Space N)) (x : Space N)
    (hF : DifferentiableAt ℝ F x) (hf : W (F x) ≠ 0)
    (hE : ∀ z, E x z ∈ regularTangent P x) {ε : ℝ} (hε : 0<ε) :
    geometricIntegrand F W E ε x ≤
      (geometricClaimConstant r ε)⁻¹ * graphTangentJacobian P (geometricNormalizedMap W F) x := by
  let T := (fderiv ℝ (geometricNormalizedMap W F) x).comp (E x).toContinuousLinearMap
  let Ω := blOmega W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ε
  have hc := geometricClaimConstant_pos r hε
  have hlow := geometricBound_lower_claim W F x hF hf (E x) hε
  have hratio := jacobian_quotient_bound T Ω hc hlow
  have hprod : 0 ≤ (geometricClaimConstant r ε)⁻¹ *
      ∏ i : Fin r, max 1 (T.toLinearMap.singularValues i.val) := by positivity
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hratio
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal T.toLinearMap.normDet_nonneg,
    ENNReal.toReal_ofReal hprod] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (tangent_truncated_product_le_graph P (geometricNormalizedMap W F) x (E x) hE) (inv_nonneg.mpr hc.le))

/-- Proposition geometricBound, with the conditions F≠0
on V and injectivity of DF restricted to E. The quotient is zero at Ω=0.
The constant is independent of W and of every integrable tangent choice E. -/
theorem geometricBound {N q m n r : ℕ} (hdim : q+m=N)
    (P : Fin q → MvPolynomial (Fin N) ℝ) (F : Fin n → MvPolynomial (Fin N) ℝ)
    (hFzero : ∀ x ∈ regularZeroSet (polynomialSystem P), polynomialSystem F x ≠ 0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (W : Space n ≃L[ℝ] Space n)
      (E : Space N → (Space r →ₗᵢ[ℝ] Space N)),
      (∀ x ∈ regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1,
        ∀ z, E x z ∈ regularTangent (polynomialSystem P) x) →
      (∀ x ∈ regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1,
        Function.Injective ((fderiv ℝ (polynomialSystem F) x).comp (E x).toContinuousLinearMap)) →
      IntegrableOn (geometricIntegrand (polynomialSystem F) W.toContinuousLinearMap E ε)
        (regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1)
        (Measure.euclideanHausdorffMeasure m) →
      (∫ x in regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1,
        geometricIntegrand (polynomialSystem F) W.toContinuousLinearMap E ε x
          ∂Measure.euclideanHausdorffMeasure m) ≤ C := by
  obtain ⟨c, hc, hgraph⟩ := normalized_graph_jacobian_integral_bound hdim P F
  let a := (geometricClaimConstant r ε)⁻¹
  have ha : 0<a := inv_pos.mpr (geometricClaimConstant_pos r hε)
  refine ⟨a*c, mul_pos ha hc, ?_⟩
  intro W E hE _hBinj hI
  let S := regularZeroSet (polynomialSystem P) ∩ Metric.ball (0 : Space N) 1
  have hWF (x : Space N) (hx : x ∈ S) : W (polynomialSystem F x) ≠ 0 := by
    intro hz
    exact hFzero x hx.1 (W.injective (by simpa using hz))
  have hS : normalizedGraphDomain P F W.toContinuousLinearMap = S := by
    apply Set.inter_eq_left.mpr
    exact hWF
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le hc.le)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (geometricIntegrand_nonneg _ _ E ε))]
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal a * ENNReal.ofReal
        (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W.toContinuousLinearMap (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m := by
      apply setLIntegral_mono' ((regularZeroSet_measurable _ (polynomialSystem_contDiff P)).inter measurableSet_ball)
      intro x hx
      rw [← ENNReal.ofReal_mul ha.le]
      apply ENNReal.ofReal_le_ofReal
      exact geometricIntegrand_le_graph (polynomialSystem P) (polynomialSystem F)
        W.toContinuousLinearMap E x
        ((polynomialSystem_contDiff F).differentiable (by norm_num)).differentiableAt
        (hWF x hx) (hE x hx) hε
    _ = ENNReal.ofReal a * ∫⁻ x in S, ENNReal.ofReal
        (graphTangentJacobian (polynomialSystem P)
          (geometricNormalizedMap W.toContinuousLinearMap (polynomialSystem F)) x)
          ∂Measure.euclideanHausdorffMeasure m := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal c := by
      apply mul_le_mul' le_rfl
      simpa only [hS] using hgraph W.toContinuousLinearMap
    _ = _ := (ENNReal.ofReal_mul ha.le).symm

end MultilinearRotationalCurvature
