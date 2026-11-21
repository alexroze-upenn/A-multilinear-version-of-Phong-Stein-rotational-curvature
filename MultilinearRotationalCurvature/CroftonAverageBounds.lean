/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonFrameAverage
import Mathlib.Analysis.Normed.Group.Bounded

/-! Finiteness and strict positivity of the averaged projection Jacobian. -/
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal BigOperators
namespace MultilinearRotationalCurvature.Crofton
variable {N m : ℕ}

def operatorCoordinates (N m : ℕ) : (Space N →L[ℝ] Space m) →ₗ[ℝ] MatrixCoordinates N m where
  toFun L := WithLp.toLp 2 (fun ij => L (EuclideanSpace.basisFun (Fin N) ℝ ij.2) ij.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixMap_operatorCoordinates (L : Space N →L[ℝ] Space m) :
    matrixMap N m (operatorCoordinates N m L) = L := by
  ext x i
  have h := congrArg (fun y : Space N => L y i)
    ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr x)
  simpa [matrixMap_apply,operatorCoordinates,EuclideanSpace.basisFun_repr,
    map_sum,map_smul,mul_comm] using h

/-- A small multiple of the adjoint frame gives a matrix strictly inside the
sampling ball with positive determinant on that frame. -/
theorem exists_positive_frameJacobian (E : Space m →ₗᵢ[ℝ] Space N) :
    ∃ A : MatrixCoordinates N m, ‖A‖ < 1 ∧ 0 < frameJacobian E A := by
  let B := operatorCoordinates N m E.toContinuousLinearMap.adjoint
  let ε : ℝ := (‖B‖+1)⁻¹
  let A := ε • B
  have he : 0 < ε := by dsimp [ε]; positivity
  have hnorm : ‖A‖ < 1 := by
    change ‖ε • B‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    dsimp [ε]
    rw [inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hmap : matrixMap N m A = ε • E.toContinuousLinearMap.adjoint := by
    change matrixMap N m (ε • B) = _
    rw [map_smul]
    congr 1
    exact matrixMap_operatorCoordinates _
  have hcomp : (matrixMap N m A).comp E.toContinuousLinearMap =
      ε • ContinuousLinearMap.id ℝ (Space m) := by
    rw [hmap,ContinuousLinearMap.smul_comp,E.adjoint_comp_self]
    rfl
  refine ⟨A,hnorm,?_⟩
  unfold frameJacobian
  rw [hcomp]
  change 0 < |LinearMap.det (ε • LinearMap.id)|
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_euclideanSpace_fin]
  exact abs_pos.mpr (pow_ne_zero _ he.ne')

theorem frameAverage_lt_top (E : Space m →ₗᵢ[ℝ] Space N) : frameAverage E < ⊤ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : MatrixCoordinates N m) 1).exists_bound_of_continuousOn
    (frameJacobian_continuous E).continuousOn
  have hbound : ∀ᵐ A ∂ballProbability (Fin m × Fin N),
      ENNReal.ofReal (frameJacobian E A) ≤ ENNReal.ofReal C := by
    filter_upwards [ballProbability_ae_mem (Fin m × Fin N)] with A hA
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      (hC A (Metric.ball_subset_closedBall hA)))
  exact (lintegral_mono_ae hbound).trans_lt (by simp [ENNReal.ofReal_lt_top])

theorem frameAverage_pos (E : Space m →ₗᵢ[ℝ] Space N) : 0 < frameAverage E := by
  let g : MatrixCoordinates N m → ℝ≥0∞ := fun A => ENNReal.ofReal (frameJacobian E A)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (frameJacobian_continuous E).measurable
  rw [frameAverage,lintegral_pos_iff_support hg]
  change 0 < ProbabilityTheory.cond volume (Metric.ball 0 1) (Function.support g)
  rw [ProbabilityTheory.cond_apply measurableSet_ball]
  apply ENNReal.mul_pos
  · exact ENNReal.inv_ne_zero.mpr
      (measure_ball_lt_top (μ := (volume : Measure (MatrixCoordinates N m)))
        (x := 0) (r := 1)).ne
  · have hopen : IsOpen (Metric.ball 0 1 ∩ Function.support g) := by
      have hs : Function.support g = {A | 0 < frameJacobian E A} := by
        ext A
        simp only [Function.mem_support,g,ne_eq,ENNReal.ofReal_eq_zero,not_le,mem_ofPred_eq]
      rw [hs]
      exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (frameJacobian_continuous E))
    apply (hopen.measure_pos volume ?_).ne'
    obtain ⟨A,hA,hJ⟩ := exists_positive_frameJacobian E
    refine ⟨A,?_,?_⟩
    · simpa only [Metric.mem_ball,dist_zero_right] using hA
    · exact (ENNReal.ofReal_pos.mpr hJ).ne'

end MultilinearRotationalCurvature.Crofton
