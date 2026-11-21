/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.External.Bezout
import MultilinearRotationalCurvature.External.Crofton

/-! The first lemma of “An estimate for real algebraic varieties”.
The degree means the product of component degrees, as defined in the statement.
The proof uses the project's Bézout and Crofton theorems through the proved
compatibility wrappers in External/Bezout.lean and External/Crofton.lean. -/
noncomputable section
open Module MeasureTheory
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- The full-rank definition in the manuscript is exactly surjectivity of dF. -/
theorem regularZeroSet_eq_rank {N q : ℕ} (F : Space N → Space q) :
    regularZeroSet F = {x | F x = 0 ∧
      finrank ℝ (fderiv ℝ F x).toLinearMap.range = q} := by
  ext x
  change (F x = 0 ∧ Function.Surjective (fderiv ℝ F x)) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [LinearMap.range_eq_top.mpr h, finrank_top, finrank_euclideanSpace_fin]
  · intro h
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa only [finrank_euclideanSpace_fin] using h

/-- Scalar polynomial evaluation is smooth, by induction on the polynomial. -/
theorem polynomial_eval_contDiff {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ 1 (fun x : Space N => MvPolynomial.eval (fun j => x j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space N => a))
  | add P Q hP hQ => simpa only [MvPolynomial.eval_add] using hP.add hQ
  | mul_X P i hP =>
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
        hP.mul (contDiff_piLp_apply 2 (i := i))

theorem polynomialSystem_contDiff {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) : ContDiff ℝ 1 (polynomialSystem P) := by
  exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr (fun i => polynomial_eval_contDiff (P i)))

/-- Polynomial representing one scalar affine slice equation. -/
def sliceEquation {N m : ℕ} (s : CroftonParameters N m) (j : Fin m) :
    MvPolynomial (Fin N) ℝ :=
  (∑ i, MvPolynomial.C ((s.1 (EuclideanSpace.basisFun (Fin N) ℝ i)) j) *
    MvPolynomial.X i) - MvPolynomial.C (s.2 j)

theorem sliceEquation_eval {N m : ℕ} (s : CroftonParameters N m)
    (j : Fin m) (x : Space N) :
    MvPolynomial.eval (fun i => x i) (sliceEquation s j) = (s.1 x - s.2) j := by
  have h := congrArg (fun y : Space N => s.1 y j)
    ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr x)
  have hsum : ∑ i, (s.1 (EuclideanSpace.basisFun (Fin N) ℝ i)) j * x i = s.1 x j := by
    simpa [EuclideanSpace.basisFun_repr, map_sum, map_smul, mul_comm] using h
  simpa [sliceEquation, MvPolynomial.eval_sum, hsum] using congrArg (fun t => t - s.2 j) hsum

theorem sliceEquation_degree_le_one {N m : ℕ} (s : CroftonParameters N m)
    (j : Fin m) : (sliceEquation s j).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Adjoin the m linear equations of the affine plane to the N-m equations P. -/
def slicedPolynomials {N q m : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (s : CroftonParameters N m) : (Fin q ⊕ Fin m) → MvPolynomial (Fin N) ℝ :=
  Sum.elim P (sliceEquation s)

theorem slicedPolynomials_eval {N q m : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (s : CroftonParameters N m) :
    polynomialSystem (slicedPolynomials P s) = slicedSystem (polynomialSystem P) s := by
  funext x
  apply PiLp.ext
  intro i
  cases i with
  | inl j => rfl
  | inr j => exact sliceEquation_eval s j x

theorem slicedPolynomials_degreeProduct_le {N q m : ℕ}
    (P : Fin q → MvPolynomial (Fin N) ℝ) (s : CroftonParameters N m) :
    degreeProduct (slicedPolynomials P s) ≤ degreeProduct P := by
  unfold degreeProduct slicedPolynomials
  rw [Fintype.prod_sum_type]
  calc
    _ ≤ (∏ i, (P i).totalDegree) * ∏ j : Fin m, (1 : ℕ) := by
      apply Nat.mul_le_mul_left
      exact Finset.prod_le_prod (fun j _ => sliceEquation_degree_le_one s j)
    _ = _ := by simp

/-- Bézout bounds EVERY transverse slice; exceptional tangential or
positive-dimensional intersections need no genericity assumption here. -/
theorem transverseSlice_encard_le {N m : ℕ} (hm : m ≤ N)
    (P : Fin (N-m) → MvPolynomial (Fin N) ℝ) (s : CroftonParameters N m) :
    (transverseSlice (polynomialSystem P) s).encard ≤ (degreeProduct P : ℕ∞) := by
  have hcard : Fintype.card (Fin (N-m) ⊕ Fin m) = N := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsub : transverseSlice (polynomialSystem P) s ⊆
      {x | polynomialSystem (slicedPolynomials P s) x = 0 ∧
        Function.Surjective (fderiv ℝ (polynomialSystem (slicedPolynomials P s)) x)} := by
    intro x hx
    rcases hx with ⟨_, hP, hL, hd⟩
    rw [slicedPolynomials_eval]
    refine ⟨?_, hd⟩
    apply PiLp.ext
    intro i
    cases i with
    | inl j => simp [slicedSystem, hP]
    | inr j => simp [slicedSystem, hL]
  exact (Set.encard_le_encard hsub).trans
    ((External.bezout_nonsingular_real hcard (slicedPolynomials P s)).trans
      (by exact_mod_cast slicedPolynomials_degreeProduct_le P s))

/-- First lemma of the algebraic-variety subsection: one constant works for
ALL polynomial systems in the fixed dimensions, including constant components.
The measure is standard Euclidean-normalized Hausdorff measure. -/
theorem algebraic_volume_bound (N m : ℕ) (hm : m ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Fin (N-m) → MvPolynomial (Fin N) ℝ,
      Measure.euclideanHausdorffMeasure m
        (regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1) ≤
          ENNReal.ofReal (C * (degreeProduct P : ℝ)) := by
  obtain ⟨C, hC, μ, hμ, hcrofton⟩ := External.crofton_regular_level_unitBall N m hm
  refine ⟨C, hC, ?_⟩
  intro P
  rw [hcrofton (polynomialSystem P) (polynomialSystem_contDiff P),
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ _ : CroftonParameters N m, (degreeProduct P : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro s
      exact ENat.toENNReal_le_natCast.mpr (transverseSlice_encard_le hm P s)
    _ = _ := by rw [lintegral_const, hμ, mul_one]

/-- In particular, the bounded regular locus has finite Hausdorff measure. -/
theorem algebraic_volume_finite {N m : ℕ} (hm : m ≤ N)
    (P : Fin (N-m) → MvPolynomial (Fin N) ℝ) :
    Measure.euclideanHausdorffMeasure m
      (regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1) < ⊤ := by
  obtain ⟨C, _, hbound⟩ := algebraic_volume_bound N m hm
  exact (hbound P).trans_lt ENNReal.ofReal_lt_top

/-- Real-valued formulation, justified by the finiteness theorem above. -/
theorem algebraic_volume_bound_real (N m : ℕ) (hm : m ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Fin (N-m) → MvPolynomial (Fin N) ℝ,
      (Measure.euclideanHausdorffMeasure m
        (regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1)).toReal ≤
          C * (degreeProduct P : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := algebraic_volume_bound N m hm
  exact ⟨C, hC, fun P => ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hC.le (Nat.cast_nonneg _)) (hbound P)⟩

end MultilinearRotationalCurvature
