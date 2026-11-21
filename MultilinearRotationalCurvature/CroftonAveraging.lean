/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonAverageBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! A finite positive dimensional averaging constant for Crofton's formula. -/
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal
namespace MultilinearRotationalCurvature.Crofton
variable {N m : ℕ}

/-- A single finite positive real constant works for every orthonormal frame
in the fixed dimensions. When no such frame exists the statement is vacuous. -/
theorem exists_frame_average_constant (N m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ E : Space m →ₗᵢ[ℝ] Space N, frameAverage E = ENNReal.ofReal κ := by
  classical
  by_cases h : Nonempty (Space m →ₗᵢ[ℝ] Space N)
  · let E := Classical.choice h
    refine ⟨(frameAverage E).toReal, ENNReal.toReal_pos (frameAverage_pos E).ne'
      (frameAverage_lt_top E).ne, ?_⟩
    intro G
    rw [frameAverage_eq G E, ENNReal.ofReal_toReal (frameAverage_lt_top E).ne]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro E
    exact (h ⟨E⟩).elim

/-- Integrating out the independent offset does not change a frame average. -/
theorem slice_frame_average (E : Space m →ₗᵢ[ℝ] Space N) :
    (∫⁻ s : CroftonParameters N m, ENNReal.ofReal |(s.1.comp E.toContinuousLinearMap).det|
      ∂sliceProbability N m) = frameAverage E := by
  have hg : Measurable (fun s : CroftonParameters N m =>
      ENNReal.ofReal |(s.1.comp E.toContinuousLinearMap).det|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.comp
      (ContinuousLinearMap.continuous_det.comp
        (continuous_fst.clm_comp continuous_const))).measurable
  rw [sliceProbability,lintegral_map hg (parameterMap_continuous N m).measurable]
  change (∫⁻ p : MatrixCoordinates N m × Space m,
      ENNReal.ofReal (frameJacobian E p.1)
      ∂(ballProbability (Fin m × Fin N)).prod (ballProbability (Fin m))) = frameAverage E
  rw [lintegral_prod (fun p : MatrixCoordinates N m × Space m => ENNReal.ofReal (frameJacobian E p.1))
    ((ENNReal.measurable_ofReal.comp
    (frameJacobian_continuous E).measurable).comp measurable_fst).aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rfl

/-- The same dimensional constant is the averaged intrinsic tangent
Jacobian at every regular point of every level set in these dimensions.
Neither polynomiality nor finite surface area is required. -/
theorem exists_tangent_average_constant (N m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ) (F : Space N → Space q), q+m=N →
      ∀ x ∈ regularZeroSet F,
        (∫⁻ A : MatrixCoordinates N m, ENNReal.ofReal (tangentJacobian F (matrixMap N m A) x)
          ∂ballProbability (Fin m × Fin N)) = ENNReal.ofReal κ ∧
        (∫⁻ s : CroftonParameters N m, ENNReal.ofReal (tangentJacobian F s.1 x)
          ∂sliceProbability N m) = ENNReal.ofReal κ := by
  obtain ⟨κ,hκ,havg⟩ := exists_frame_average_constant N m
  refine ⟨κ,hκ,?_⟩
  intro q F hdim x hx
  let K := regularTangent F x
  have hkm : finrank ℝ K = m := ManifoldGraph.tangent_dimension hdim F x hx
  let b : OrthonormalBasis (Fin m) ℝ K := by
    rw [← hkm]
    exact stdOrthonormalBasis ℝ K
  let E : Space m →ₗᵢ[ℝ] Space N := K.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hE (z : Space m) : E z ∈ regularTangent F x := (b.repr.symm z).2
  have hj (L : Space N →L[ℝ] Space m) :
      tangentJacobian F L x = |(L.comp E.toContinuousLinearMap).det| :=
    tangentJacobian_eq_frame_abs_det hdim F L x hx E hE
  constructor
  · calc
      _ = frameAverage E := by
        apply lintegral_congr
        intro A
        rw [hj]
        rfl
      _ = _ := havg E
  · calc
      _ = frameAverage E := by
        simp_rw [hj]
        exact slice_frame_average E
      _ = _ := havg E

end MultilinearRotationalCurvature.Crofton
