/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricIntegral

/-! The analytic assembly in `integralBoundLemma`. All integrals are initially
nonnegative extended integrals, so no integrability is assumed in the estimate. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace MultilinearRotationalCurvature

/-- Independent choices commute with finite products of suprema, including
zero and infinite factors. -/
theorem ennreal_prod_iSup {ι Y : Type*} [Nonempty Y]
    (s : Finset ι) (f : ι → Y → ℝ≥0∞) :
    (∏ i ∈ s, ⨆ y, f i y) = ⨆ y : ι → Y, ∏ i ∈ s, f i (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    apply le_antisymm
    · rw [Finset.prod_insert hi, ih, ENNReal.iSup_mul]
      apply iSup_le
      intro a
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro y
      apply le_iSup_of_le (Function.update y i a)
      rw [Finset.prod_insert hi, Function.update_self]
      apply le_of_eq
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    · apply iSup_le
      intro y
      exact Finset.prod_le_prod (fun j _ => le_iSup (f j) (y j))

/-- The supremum step in the manuscript, without assuming that suprema are
attained or that the functions are measurable. -/
theorem prod_lintegral_le_of_pointwise_product {ι Y : Type*}
    [Fintype ι] [Nonempty Y] [MeasurableSpace Y]
    (μ : ι → Measure Y) (f g ρ : ι → Y → ℝ≥0∞)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hfg : ∀ i y, f i y ≤ ρ i y * g i y)
    (hρ : ∀ y : ι → Y, ∏ i, ρ i (y i) ^ p i ≤ C) :
    (∏ i, (∫⁻ y, f i y ∂μ i) ^ p i) ≤
      C * ∏ i, (∫⁻ y, g i y ∂μ i) ^ p i := by
  classical
  let A : ι → ℝ≥0∞ := fun i => ⨆ y, ρ i y
  have hA : ∏ i, A i ^ p i ≤ C := by
    have he (i : ι) : A i ^ p i = ⨆ y, ρ i y ^ p i :=
      (ENNReal.orderIsoRpow (p i) (hp i)).map_iSup _
    simp_rw [he]
    rw [ennreal_prod_iSup]
    exact iSup_le hρ
  by_cases hz : ∃ i, A i = 0
  · obtain ⟨i, hi⟩ := hz
    have hf : f i = 0 := by
      funext y
      apply le_antisymm _ zero_le
      calc
        f i y ≤ A i * g i y :=
          (hfg i y).trans (mul_le_mul' (le_iSup (ρ i) y) le_rfl)
        _ = 0 := by rw [hi, zero_mul]
    have hzero : (∫⁻ y, f i y ∂μ i) ^ p i = 0 := by
      simp [hf, ENNReal.zero_rpow_of_pos (hp i)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    exact zero_le
  have hA0 (i : ι) : A i ≠ 0 := fun hi => hz ⟨i, hi⟩
  have hpow0 (i : ι) : A i ^ p i ≠ 0 :=
    fun hi => hA0 i ((ENNReal.rpow_eq_zero_iff_of_pos (hp i)).mp hi)
  have hAtop (i : ι) : A i ≠ ⊤ := by
    intro hi
    have ht : ∏ j, A j ^ p j = ⊤ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi,
        ENNReal.top_rpow_of_pos (hp i)]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr (fun j _ => hpow0 j))
    exact hC (top_le_iff.mp (ht ▸ hA))
  calc
    _ ≤ ∏ i, (A i * ∫⁻ y, g i y ∂μ i) ^ p i := by
      apply Finset.prod_le_prod
      intro i _
      apply ENNReal.rpow_le_rpow _ (hp i).le
      rw [← lintegral_const_mul' _ _ (hAtop i)]
      exact lintegral_mono (fun y =>
        (hfg i y).trans (mul_le_mul' (le_iSup (ρ i) y) le_rfl))
    _ = (∏ i, A i ^ p i) * ∏ i, (∫⁻ y, g i y ∂μ i) ^ p i := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (hp _).le]
      exact Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul' hA le_rfl

/-- The claim inside `integralBoundLemma`, for an arbitrary differentiable F
and an orthonormal parametrization of the chosen tangent directions. -/
theorem integralBound_jacobian {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space r →ₗᵢ[ℝ] Space N)
    (x : Space N) (hF : DifferentiableAt ℝ F x) (hf : W (F x) ≠ 0) :
    ((fderiv ℝ (geometricNormalizedMap W F) x).comp E.toContinuousLinearMap).toLinearMap.normDet =
      blQ W (F x) ((fderiv ℝ F x).comp E.toContinuousLinearMap) /
        ‖W (F x)‖ ^ (r + 1) := by
  let B := (fderiv ℝ F x).comp E.toContinuousLinearMap
  have he : (fderiv ℝ (geometricNormalizedMap W F) x).comp E.toContinuousLinearMap =
      radialAffineDerivative (W (F x)) (W.comp B) := by
    rw [geometricNormalizedMap_fderiv W F x hF hf]
    ext z
    simp [B, radialAffineDerivative, perpDerivative]
  have ha : augmentedMap (W (F x)) (W.comp B) = W.comp (augmentedMap (F x) B) := by
    ext z
    simp [augmentedMap_apply]
  rw [he]
  simpa only [map_zero, add_zero, ha, blQ] using
    radialAffineDerivative_normDet (W (F x)) (W.comp B) 0 (by simpa using hf)

/-- Localized geometric bound in the nonnegative-integral formulation. The
nonvanishing of F is required only on A, and no integrability is assumed. -/
theorem geometricBound_lintegral {N q m n r : ℕ} (hdim : q + m = N)
    (P : Fin q → MvPolynomial (Fin N) ℝ) (F : Fin n → MvPolynomial (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Space n ≃L[ℝ] Space n)
      (A : Set (Space N)) (E : Space N → (Space r →ₗᵢ[ℝ] Space N)),
      MeasurableSet A → A ⊆ normalizedGraphDomain P F W.toContinuousLinearMap →
      (∀ x ∈ A, ∀ z, E x z ∈ regularTangent (polynomialSystem P) x) →
      (∫⁻ x in A, ENNReal.ofReal
        (geometricIntegrand (polynomialSystem F) W.toContinuousLinearMap E ε x)
          ∂Measure.euclideanHausdorffMeasure m) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, hgraph⟩ := normalized_graph_jacobian_integral_bound hdim P F
  let a := (geometricClaimConstant r ε)⁻¹
  have ha : 0 < a := inv_pos.mpr (geometricClaimConstant_pos r hε)
  refine ⟨a * c, mul_pos ha hc, ?_⟩
  intro W A E hA hsub hE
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
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal c := by
      exact mul_le_mul' le_rfl
        ((lintegral_mono_set hsub).trans (hgraph W.toContinuousLinearMap))
    _ = _ := (ENNReal.ofReal_mul ha.le).symm

/-- The cancellation used in the proof of `integralBoundLemma`. -/
theorem integralBound_kernel_factorization {N n r : ℕ} (F : Space N → Space n)
    (W : Space n →L[ℝ] Space n) (E : Space N → (Space r →ₗᵢ[ℝ] Space N))
    (ε : ℝ) (x : Space N) (hF : DifferentiableAt ℝ F x) (hf : W (F x) ≠ 0)
    (hQ : blQ W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ≠ 0)
    (hΩ : (blOmega W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ε).toReal ≠ 0)
    (η : ℝ) :
    η / ‖W (F x)‖ ^ (r + 1) =
      ((blOmega W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap) ε).toReal /
        blQ W (F x) ((fderiv ℝ F x).comp (E x).toContinuousLinearMap)) *
        (η * geometricIntegrand F W E ε x) := by
  rw [geometricIntegrand, integralBound_jacobian F W (E x) x hF hf]
  field_simp [hQ, hΩ]

/-- Inverting the determinant testing bound. The ratios are positive on
the active support; no convention concerning division by zero is used here. -/
theorem integralBound_inverse_product {ι : Type*} [Fintype ι]
    (Q Ω p : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hΩ : ∀ i, 0 < Ω i)
    (C : ℝ) (h : 1 ≤ C * ∏ i, (Q i / Ω i) ^ p i) :
    (∏ i, (Ω i / Q i) ^ p i) ≤ C := by
  have ht : 0 < ∏ i, (Q i / Ω i) ^ p i :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (div_pos (hQ i) (hΩ i)) _)
  have he : (∏ i, (Ω i / Q i) ^ p i) = (∏ i, (Q i / Ω i) ^ p i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.inv_rpow (div_nonneg (hQ i).le (hΩ i).le)]
    congr 1
    exact (inv_div _ _).symm
  rw [he, inv_eq_one_div]
  exact (div_le_iff₀ ht).mpr h

/-- Transfer a nonnegative-integral estimate to the ordinary real-integral
notation used in the manuscript. For integrable kernels this is an equality;
the estimate also respects Mathlib's zero value for undefined integrals. -/
theorem prod_integral_le_of_lintegral_bound {ι Y : Type*} [Fintype ι]
    [MeasurableSpace Y] (μ : ι → Measure Y) (f : ι → Y → ℝ)
    (hf : ∀ i, ∀ᵐ y ∂μ i, 0 ≤ f i y) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : (∏ i, (∫⁻ y, ENNReal.ofReal (f i y) ∂μ i) ^ p i) ≤ ENNReal.ofReal B) :
    (∏ i, (∫ y, f i y ∂μ i) ^ p i) ≤ B := by
  have hint (i : ι) : ENNReal.ofReal (∫ y, f i y ∂μ i) ≤
      ∫⁻ y, ENNReal.ofReal (f i y) ∂μ i := by
    by_cases hi : Integrable (f i) (μ i)
    · exact (ofReal_integral_eq_lintegral_ofReal hi (hf i)).le
    · simp [integral_undef hi]
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg
    (integral_nonneg_of_ae (hf i)) _)]
  calc
    _ = ∏ i, ENNReal.ofReal (∫ y, f i y ∂μ i) ^ p i := by
      apply Finset.prod_congr rfl
      intro i _
      exact (ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae (hf i)) (hp i)).symm
    _ ≤ ∏ i, (∫⁻ y, ENNReal.ofReal (f i y) ∂μ i) ^ p i :=
      Finset.prod_le_prod (fun i _ => ENNReal.rpow_le_rpow (hint i) (hp i))
    _ ≤ _ := hbound

/-- `integralBoundLemma`, with the implicit constant made explicit. The
ambient polynomial fibers and F may vary with k. The exponent is p_k in
the proof (in the local theorem, q_k/(d_k+1)), and d_k=r_k+1.

The testing hypothesis is written with left side 1, i.e. for unimodular W.
The conclusion uses normalized Euclidean surface measure, as geometricBound
does. The factor involving M records the cutoff bounds suppressed by ≲.
Positivity of Q and Ω on nonempty active supports is derived from the
testing hypothesis, rather than assumed. The geometric integral bound is proved, not assumed. -/
theorem integralBoundLemma_lintegral {N q m n l : ℕ} (hdim : q + m = N)
    (r : Fin l → ℕ)
    (P : Fin l → Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin l → Fin n → MvPolynomial (Fin N) ℝ)
    (p : Fin l → ℝ) (hp : ∀ k, 0 < p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (W : Space n ≃L[ℝ] Space n)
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
  have hgeo (k : Fin l) := geometricBound_lintegral (r := r k) hdim (P k) (F k) hε
  choose c hc hgeo using hgeo
  let K : ℝ := ∏ k, (c k) ^ p k
  have hK : 0 < K := Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hc k) _)
  refine ⟨K, hK, ?_⟩
  intro W A E η M C hA hsub hE hη hC htest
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
    exact mul_le_mul' le_rfl (hgeo k W (A k) (E k) (hA k) (hsub k) (hE k))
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


/-- The manuscript's integral bound in ordinary real-integral notation.
The stronger nonnegative-integral version is `integralBoundLemma_lintegral`. -/
theorem integralBoundLemma {N q m n l : ℕ} (hdim : q + m = N)
    (r : Fin l → ℕ)
    (P : Fin l → Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin l → Fin n → MvPolynomial (Fin N) ℝ)
    (p : Fin l → ℝ) (hp : ∀ k, 0 < p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (W : Space n ≃L[ℝ] Space n)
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
      (∏ k, (∫ y in A k,
        η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1)
          ∂Measure.euclideanHausdorffMeasure m) ^ p k) ≤
        (C * K) * ∏ k, (M k : ℝ) ^ p k := by
  obtain ⟨K, hK, hbound⟩ := integralBoundLemma_lintegral hdim r P F p hp hε
  refine ⟨K, hK, ?_⟩
  intro W A E η M C hA hsub hE hη hC htest
  have hb := hbound W A E η M C hA hsub hE hη hC htest
  have hM : ∀ k, 0 ≤ (M k : ℝ) ^ p k :=
    fun k => Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have he : ENNReal.ofReal (C * K) * ∏ k, ENNReal.ofReal (M k) ^ p k =
      ENNReal.ofReal ((C * K) * ∏ k, (M k : ℝ) ^ p k) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC hK.le),
      ENNReal.ofReal_prod_of_nonneg (fun k _ => hM k)]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    exact ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (hp k).le
  rw [he] at hb
  apply prod_integral_le_of_lintegral_bound
    (fun k => (Measure.euclideanHausdorffMeasure m).restrict (A k))
    (fun k y => η k y / ‖W (polynomialSystem (F k) y)‖ ^ (r k + 1))
    _ p (fun k => (hp k).le)
    (mul_nonneg (mul_nonneg hC hK.le) (Finset.prod_nonneg (fun k _ => hM k))) hb
  intro k
  filter_upwards [ae_restrict_mem (hA k)] with y hy
  exact div_nonneg (hη k y hy).1 (pow_nonneg (norm_nonneg _) _)

end MultilinearRotationalCurvature
