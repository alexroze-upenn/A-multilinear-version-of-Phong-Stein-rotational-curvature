/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphRegularity

/-! The scaled normalized graph is covered by bounded regular polynomial patches. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace MultilinearRotationalCurvature

theorem graphPatch_eval {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (W : Space n →L[ℝ] Space n) (j : Fin n)
    (z : Space (N+n)) :
    polynomialSystem (graphPatchPolynomials P F W j) z =
      graphPatchMap (polynomialSystem P) (fun x => W (polynomialSystem F x)) j ((2:ℝ) • z) := by
  ext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [polynomialSystem, graphPatchPolynomials, graphPatchMap, graphPair, graphPullback_eval]
  · simp only [polynomialSystem, PiLp.toLp_apply, graphPatchPolynomials, Fin.append_right,
      graphPatchMap, graphPair, spherePatch]
    by_cases hk : k=j
    · subst k
      simp [graphVariableY, PiLp.norm_sq_eq_of_L2, graphY, Real.norm_eq_abs, mul_pow, sq_abs]
    · simp [hk, graphVariableY, graphWF_eval, graphY, polynomialSystem]

/-- The normalized graph is scaled by 1/2 to fit in the unit ambient ball. -/
def scaledNormalizedGraph {N n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Space N → Space n) (x : Space N) : Space (N+n) :=
  (1/2:ℝ) • graphPair x (geometricNormalizedMap W F x)

theorem scaledNormalizedGraph_regular_patch {N q n : ℕ}
    (P : Fin q → MvPolynomial (Fin N) ℝ) (F : Fin n → MvPolynomial (Fin N) ℝ)
    (W : Space n →L[ℝ] Space n) (x : Space N)
    (hx : x ∈ regularZeroSet (polynomialSystem P))
    (hf : W (polynomialSystem F x) ≠ 0) (j : Fin n)
    (hj : W (polynomialSystem F x) j ≠ 0) :
    scaledNormalizedGraph W (polynomialSystem F) x ∈
      regularZeroSet (polynomialSystem (graphPatchPolynomials P F W j)) := by
  let A := fun x => W (polynomialSystem F x)
  let y := geometricNormalizedMap W (polynomialSystem F) x
  let u := graphPair x y
  let z := scaledNormalizedGraph W (polynomialSystem F) x
  let R := graphPatchMap (polynomialSystem P) A j
  have hy : ‖y‖=1 := norm_smul_inv_norm hf
  have ha : A x=‖A x‖ • y := by
    dsimp [A, y, geometricNormalizedMap]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf), one_smul]
  have hscale : (2:ℝ) • z=u := by
    simp [z, scaledNormalizedGraph, u, y, smul_smul]
  have heq : polynomialSystem (graphPatchPolynomials P F W j) =
      fun w => R ((2:ℝ) • w) := by
    funext w
    simpa [R, A] using graphPatch_eval P F W j w
  have hR : ContDiff ℝ 1 R := by
    have hfunc : R = fun w => polynomialSystem (graphPatchPolynomials P F W j) ((1/2:ℝ) • w) := by
      funext w
      rw [heq]
      simp [smul_smul]
    rw [hfunc]
    exact (polynomialSystem_contDiff _).comp (contDiff_id.const_smul (1/2:ℝ))
  have hPs := hx.2
  have hRs := graphPatchMap_surjective (polynomialSystem P) A j x y
    (hR.differentiable (by norm_num)).differentiableAt
    ((polynomialSystem_contDiff P).differentiable (by norm_num)).differentiableAt hPs hy ha hj
  refine ⟨?_, ?_⟩
  · change polynomialSystem (graphPatchPolynomials P F W j) z = 0
    rw [heq]
    change R ((2:ℝ) • z)=0
    rw [hscale]
    apply graphXY_ext
    · simp [R, u, graphPatchMap, hx.1]
    · simp only [R, u, graphPatchMap, graphX_pair, graphY_pair, map_zero]
      ext i
      by_cases hi : i=j
      · simp [spherePatch, hi, hy]
      · simp only [spherePatch, PiLp.toLp_apply, ite_eq_right hi, PiLp.zero_apply]
        rw [ha]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
  · have hRu : HasFDerivAt R (fderiv ℝ R u) ((2:ℝ) • z) := by
      rw [hscale]
      exact ((hR.differentiable (by norm_num)).differentiableAt).hasFDerivAt
    have hD := hRu.comp z ((hasFDerivAt_id z).const_smul (2:ℝ))
    rw [heq]
    change Function.Surjective (fderiv ℝ (R ∘ fun w => (2:ℝ) • w) z)
    rw [hD.fderiv]
    apply hRs.comp
    intro w
    refine ⟨(1/2:ℝ) • w, ?_⟩
    simp [smul_smul]

def normalizedGraphDomain {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (W : Space n →L[ℝ] Space n) : Set (Space N) :=
  regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1 ∩
    {x | W (polynomialSystem F x) ≠ 0}

theorem scaledNormalizedGraph_mem_ball {N n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Space N → Space n) (x : Space N) (hx : ‖x‖<1) (hf : W (F x) ≠ 0) :
    scaledNormalizedGraph W F x ∈ Metric.ball 0 1 := by
  have hy : ‖geometricNormalizedMap W F x‖=1 := norm_smul_inv_norm hf
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖scaledNormalizedGraph W F x‖^2 = (1/4:ℝ)*(‖x‖^2+1) := by
    simp only [scaledNormalizedGraph, norm_smul, Real.norm_eq_abs,
      mul_pow, graphPair_norm_sq, hy, one_pow]
    norm_num
  nlinarith [norm_nonneg x, norm_nonneg (scaledNormalizedGraph W F x)]

theorem scaledNormalizedGraph_cover {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (W : Space n →L[ℝ] Space n) :
    scaledNormalizedGraph W (polynomialSystem F) '' normalizedGraphDomain P F W ⊆
      ⋃ j : Fin n, regularZeroSet (polynomialSystem (graphPatchPolynomials P F W j)) ∩
        Metric.ball 0 1 := by
  rintro _ ⟨x, ⟨⟨hx, hb⟩, hf⟩, rfl⟩
  have hj : ∃ j : Fin n, W (polynomialSystem F x) j ≠ 0 := by
    by_contra! h
    apply hf
    ext j
    exact h j
  obtain ⟨j, hj⟩ := hj
  apply Set.mem_iUnion.mpr
  refine ⟨j, scaledNormalizedGraph_regular_patch P F W x hx hf j hj, ?_⟩
  exact scaledNormalizedGraph_mem_ball W (polynomialSystem F) x
    (by simpa using hb) hf

/-- A dimension/degree bound for graph area, uniform over every matrix W. -/
theorem normalized_graph_area_bound {N q m n : ℕ} (hdim : q+m=N)
    (P : Fin q → MvPolynomial (Fin N) ℝ) (F : Fin n → MvPolynomial (Fin N) ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ W : Space n →L[ℝ] Space n,
      Measure.euclideanHausdorffMeasure m
        (scaledNormalizedGraph W (polynomialSystem F) '' normalizedGraphDomain P F W) ≤
          ENNReal.ofReal C := by
  obtain ⟨c, hc, hvol⟩ := algebraic_volume_bound_codim (N+n) (q+n) m (by omega)
  let B : ℕ := graphDegreeBudget P F ^ (q+n)
  have hB (W : Space n →L[ℝ] Space n) (j : Fin n) :
      degreeProduct (graphPatchPolynomials P F W j) ≤ B := by
    calc
      _ ≤ ∏ _ : Fin (q+n), graphDegreeBudget P F := by
        exact Finset.prod_le_prod (fun i _ => graphPatch_degree_bound P F W j i)
      _ = _ := by simp [B]
  refine ⟨(n:ℝ)*c*(B:ℝ)+1, by positivity, ?_⟩
  intro W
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
        (by exact_mod_cast hB W j) hc.le))
    _ = ENNReal.ofReal ((n:ℝ)*c*(B:ℝ)) := by
      simp [tsum_fintype, ENNReal.ofReal_mul, hc.le, Nat.cast_nonneg, mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end MultilinearRotationalCurvature
