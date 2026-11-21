/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AlgebraicVarietyDefs
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A concrete probability distribution on affine-slice parameters: uniform
Lebesgue distributions on the Frobenius matrix ball and the offset ball. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ProbabilityTheory
namespace MultilinearRotationalCurvature.Crofton

instance croftonParameters_borelSpace (N m : ℕ) : BorelSpace (CroftonParameters N m) := ⟨rfl⟩

abbrev MatrixCoordinates (N m : ℕ) := EuclideanSpace ℝ (Fin m × Fin N)

def curryCoordinates (N m : ℕ) : MatrixCoordinates N m →ₗ[ℝ] Matrix (Fin m) (Fin N) ℝ where
  toFun A i j := A (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixLinear (N m : ℕ) : MatrixCoordinates N m →ₗ[ℝ] (Space N →L[ℝ] Space m) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toEuclideanLin.toLinearMap.comp (curryCoordinates N m))

def matrixMap (N m : ℕ) : MatrixCoordinates N m →L[ℝ] (Space N →L[ℝ] Space m) :=
  (matrixLinear N m).toContinuousLinearMap

@[simp] theorem matrixMap_apply {N m : ℕ} (A : MatrixCoordinates N m) (x : Space N) (i : Fin m) :
    matrixMap N m A x i = ∑ j, A (i,j) * x j := by
  rfl

/-- The Euclidean coordinate norm is the Frobenius norm and dominates the
operator norm, including when either matrix dimension is zero. -/
theorem matrixMap_norm_le {N m : ℕ} (A : MatrixCoordinates N m) :
    ‖matrixMap N m A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
    EuclideanSpace.real_norm_sq_eq A, EuclideanSpace.real_norm_sq_eq x]
  simp only [matrixMap_apply, Fintype.sum_prod_type]
  calc
    ∑ i, (∑ j, A (i,j) * x j) ^ 2 ≤
        ∑ i, (∑ j, A (i,j) ^ 2) * ∑ j, x j ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    _ = _ := by rw [Finset.sum_mul]

/-- Uniform probability measure on the open unit ball, also valid in dimension zero. -/
def ballProbability (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.cond volume (Metric.ball 0 1)

instance ballProbability_isProbability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (ballProbability ι) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

theorem ballProbability_ae_mem (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂ballProbability ι, x ∈ Metric.ball 0 1 := by
  apply ae_iff.mpr
  change (ProbabilityTheory.cond volume (Metric.ball 0 1)) (Metric.ball 0 1)ᶜ = 0
  simp [ProbabilityTheory.cond, Measure.restrict_apply, measurableSet_ball.compl]

def parameterMap (N m : ℕ) : MatrixCoordinates N m × Space m → CroftonParameters N m :=
  fun p => (matrixMap N m p.1, p.2)

theorem parameterMap_continuous (N m : ℕ) : Continuous (parameterMap N m) :=
  ((matrixMap N m).continuous.comp continuous_fst).prodMk continuous_snd

/-- The concrete measure to be used in the Crofton averaging step. -/
def sliceProbability (N m : ℕ) : Measure (CroftonParameters N m) :=
  Measure.map (parameterMap N m)
    ((ballProbability (Fin m × Fin N)).prod (ballProbability (Fin m)))

instance sliceProbability_isProbability (N m : ℕ) :
    IsProbabilityMeasure (sliceProbability N m) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (parameterMap_continuous N m).measurable.aemeasurable).mpr inferInstance

/-- Almost every sampled map has operator norm below one, and almost every
sampled offset lies in the unit ball. -/
theorem sliceProbability_ae_bounds (N m : ℕ) :
    ∀ᵐ s ∂sliceProbability N m, ‖s.1‖ < 1 ∧ ‖s.2‖ < 1 := by
  have htarget : MeasurableSet {s : CroftonParameters N m | ‖s.1‖ < 1 ∧ ‖s.2‖ < 1} :=
    (isOpen_lt continuous_fst.norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_snd.norm continuous_const).measurableSet
  unfold sliceProbability
  apply (ae_map_iff (parameterMap_continuous N m).measurable.aemeasurable htarget).mpr
  have hA : ∀ᵐ A ∂ballProbability (Fin m × Fin N), ‖A‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using ballProbability_ae_mem (Fin m × Fin N)
  have ht : ∀ᵐ t ∂ballProbability (Fin m), ‖t‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using ballProbability_ae_mem (Fin m)
  have hsource : MeasurableSet {p : MatrixCoordinates N m × Space m | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} :=
    (isOpen_lt continuous_fst.norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_snd.norm continuous_const).measurableSet
  have hp : ∀ᵐ p ∂(ballProbability (Fin m × Fin N)).prod (ballProbability (Fin m)),
      ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 :=
    (Measure.ae_prod_iff_ae_ae hsource).mpr
      (hA.mono (fun A hA => ht.mono (fun t ht => ⟨hA,ht⟩)))
  filter_upwards [hp] with p hp
  exact ⟨(matrixMap_norm_le p.1).trans_lt hp.1, hp.2⟩

/-- A contraction sends the open unit ball into itself. Consequently the
omitted offsets cannot contribute intersections with the ambient unit ball. -/
theorem norm_apply_lt_one {N m : ℕ} (L : Space N →L[ℝ] Space m)
    (hL : ‖L‖ ≤ 1) (x : Space N) (hx : x ∈ Metric.ball 0 1) : ‖L x‖ < 1 := by
  have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  calc
    ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    _ < 1 := by simpa using hx'

theorem slice_empty_of_offset_outside {N m : ℕ} (L : Space N →L[ℝ] Space m)
    (hL : ‖L‖ ≤ 1) (t : Space m) (ht : 1 ≤ ‖t‖) :
    {x | x ∈ Metric.ball 0 1 ∧ L x = t} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hxt⟩
  have hn := norm_apply_lt_one L hL x hx
  rw [hxt] at hn
  exact (not_lt_of_ge ht) hn

end MultilinearRotationalCurvature.Crofton
