/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonOrthogonal
import MultilinearRotationalCurvature.CroftonTangent

/-! Independence of the averaged projection determinant from the tangent frame. -/
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal
namespace MultilinearRotationalCurvature.Crofton
variable {N m : ℕ}

def frameJacobian (E : Space m →ₗᵢ[ℝ] Space N) (A : MatrixCoordinates N m) : ℝ :=
  |((matrixMap N m A).comp E.toContinuousLinearMap).det|

theorem frameJacobian_continuous (E : Space m →ₗᵢ[ℝ] Space N) : Continuous (frameJacobian E) :=
  continuous_abs.comp (ContinuousLinearMap.continuous_det.comp
    ((matrixMap N m).continuous.clm_comp continuous_const))

def frameAverage (E : Space m →ₗᵢ[ℝ] Space N) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (frameJacobian E A) ∂ballProbability (Fin m × Fin N)

/-- Any two orthonormal m-frames in the same ambient space are related by
an ambient orthogonal transformation, including dimension zero. -/
theorem exists_frame_rotation (E G : Space m →ₗᵢ[ℝ] Space N) :
    ∃ Q : Space N ≃ₗᵢ[ℝ] Space N, ∀ x, Q (E x) = G x := by
  let J : E.toLinearMap.range →ₗᵢ[ℝ] Space N :=
    G.comp E.equivRange.symm.toLinearIsometry
  let T := J.extend
  let Q := LinearIsometryEquiv.ofSurjective T
    (LinearMap.injective_iff_surjective.mp T.injective)
  refine ⟨Q,?_⟩
  intro x
  have h := J.extend_apply (E.equivRange x)
  change T (E x) = G x
  change T (E x) = G (E.equivRange.symm (E.equivRange x)) at h
  rwa [E.equivRange.symm_apply_apply] at h

theorem frameAverage_eq (E G : Space m →ₗᵢ[ℝ] Space N) : frameAverage E = frameAverage G := by
  obtain ⟨Q,hQ⟩ := exists_frame_rotation E G
  have hc (A : MatrixCoordinates N m) : frameJacobian E (rotateMatrices Q A) = frameJacobian G A := by
    unfold frameJacobian
    rw [matrixMap_rotate]
    have hcomp : ((matrixMap N m A).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).comp
        E.toContinuousLinearMap = (matrixMap N m A).comp G.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      change matrixMap N m A (Q (E x)) = matrixMap N m A (G x)
      rw [hQ]
    rw [hcomp]
  have hi := (rotateMatrices_preserving (m := m) Q).lintegral_comp
    (ENNReal.measurable_ofReal.comp (frameJacobian_continuous E).measurable)
  simpa only [Function.comp_apply,hc,frameAverage] using hi.symm

end MultilinearRotationalCurvature.Crofton
