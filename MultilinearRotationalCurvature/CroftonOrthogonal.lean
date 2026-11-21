/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonSampling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal invariance of the Frobenius matrix-ball distribution. -/
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal BigOperators
namespace MultilinearRotationalCurvature.Crofton
variable {N m : ℕ}

def matrixRow (A : MatrixCoordinates N m) (i : Fin m) : Space N :=
  WithLp.toLp 2 (fun j => A (i,j))

def rotateMatricesLinear (Q : Space N ≃ₗᵢ[ℝ] Space N) :
    MatrixCoordinates N m →ₗ[ℝ] MatrixCoordinates N m where
  toFun A := WithLp.toLp 2 (fun ij => Q.symm (matrixRow A ij.1) ij.2)
  map_add' A B := by
    ext ij
    change Q.symm (matrixRow (A+B) ij.1) ij.2 = _
    have h : matrixRow (A+B) ij.1 = matrixRow A ij.1 + matrixRow B ij.1 := by ext j; rfl
    rw [h,map_add]; rfl
  map_smul' c A := by
    ext ij
    change Q.symm (matrixRow (c • A) ij.1) ij.2 = _
    have h : matrixRow (c • A) ij.1 = c • matrixRow A ij.1 := by ext j; rfl
    rw [h,map_smul]; rfl

theorem matrixRow_rotate (Q : Space N ≃ₗᵢ[ℝ] Space N) (A : MatrixCoordinates N m) (i : Fin m) :
    matrixRow (rotateMatricesLinear Q A) i = Q.symm (matrixRow A i) := by ext j; rfl

theorem rotateMatrices_norm (Q : Space N ≃ₗᵢ[ℝ] Space N) (A : MatrixCoordinates N m) :
    ‖rotateMatricesLinear Q A‖ = ‖A‖ := by
  have hr (B : MatrixCoordinates N m) : ‖B‖^2 = ∑ i, ‖matrixRow B i‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, matrixRow]
  have he : ‖rotateMatricesLinear Q A‖^2 = ‖A‖^2 := by
    rw [hr,hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [matrixRow_rotate,Q.symm.norm_map]
  nlinarith [norm_nonneg (rotateMatricesLinear Q A),norm_nonneg A]

/-- Right composition of operators by an orthogonal transformation, acting
isometrically on Frobenius matrix coordinates. -/
def rotateMatrices (Q : Space N ≃ₗᵢ[ℝ] Space N) :
    MatrixCoordinates N m ≃ₗᵢ[ℝ] MatrixCoordinates N m :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := rotateMatricesLinear Q, norm_map' := rotateMatrices_norm Q }
    (LinearMap.injective_iff_surjective.mp
      (show Function.Injective (rotateMatricesLinear Q) from
        (show MatrixCoordinates N m →ₗᵢ[ℝ] MatrixCoordinates N m from
          ⟨rotateMatricesLinear Q,rotateMatrices_norm Q⟩).injective))

theorem matrixMap_rotate (Q : Space N ≃ₗᵢ[ℝ] Space N) (A : MatrixCoordinates N m) :
    matrixMap N m (rotateMatrices Q A) = (matrixMap N m A).comp Q.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  have h := Q.inner_map_map (Q.symm (matrixRow A i)) x
  rw [Q.apply_symm_apply] at h
  change (∑ j, Q.symm (matrixRow A i) j * x j) = ∑ j, A (i,j) * (Q x) j
  simpa [PiLp.inner_apply,matrixRow,mul_comm] using h.symm

/-- Every orthogonal change of Euclidean coordinates preserves normalized
Lebesgue measure on the unit ball. -/
theorem ballProbability_preserving {ι : Type*} [Fintype ι]
    (Q : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving Q (ballProbability ι) (ballProbability ι) := by
  have hpre : Q ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext x
    simp only [mem_preimage,Metric.mem_ball,dist_zero_right,Q.norm_map]
  have hr := Q.measurePreserving.restrict_preimage
    (s := Metric.ball (0 : EuclideanSpace ℝ ι) 1) measurableSet_ball
  rw [hpre] at hr
  exact hr.smul_measure _

theorem rotateMatrices_preserving (Q : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (rotateMatrices (m := m) Q)
      (ballProbability (Fin m × Fin N)) (ballProbability (Fin m × Fin N)) :=
  ballProbability_preserving _

def rotateParameters (Q : Space N ≃ₗᵢ[ℝ] Space N) (s : CroftonParameters N m) :
    CroftonParameters N m := (s.1.comp Q.toContinuousLinearEquiv.toContinuousLinearMap,s.2)

theorem rotateParameters_continuous (Q : Space N ≃ₗᵢ[ℝ] Space N) :
    Continuous (rotateParameters (m := m) Q) :=
  (continuous_fst.clm_comp continuous_const).prodMk continuous_snd

/-- The full affine-slice probability, including the independent offset,
is invariant under orthogonal changes of ambient coordinates. -/
theorem sliceProbability_rotation_preserving (Q : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (rotateParameters (m := m) Q)
      (sliceProbability N m) (sliceProbability N m) := by
  have hp := (rotateMatrices_preserving (m := m) Q).prod
    (MeasurePreserving.id (ballProbability (Fin m)))
  have he : rotateParameters (m := m) Q ∘ parameterMap N m =
      parameterMap N m ∘ Prod.map (rotateMatrices (m := m) Q) id := by
    funext p
    apply Prod.ext
    · exact (matrixMap_rotate Q p.1).symm
    · rfl
  refine ⟨(rotateParameters_continuous Q).measurable,?_⟩
  unfold sliceProbability
  rw [Measure.map_map (rotateParameters_continuous Q).measurable
    (parameterMap_continuous N m).measurable,he,
    ← Measure.map_map (parameterMap_continuous N m).measurable hp.measurable,hp.map_eq]

end MultilinearRotationalCurvature.Crofton
