/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricClaim

/-! The geometric lower claim in the original W,F,DF notation. -/
noncomputable section
open Module MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace MultilinearRotationalCurvature

/-- Scaling to a unit base vector converts the perpendicular derivative into
the derivative of radial normalization. -/
theorem normalized_perpDerivative {r n : ℕ} (a : Space n)
    (C : Space r →L[ℝ] Space n) (ha : a ≠ 0) :
    perpDerivative (‖a‖⁻¹ • a) (‖a‖⁻¹ • C) = radialAffineDerivative a C := by
  have hv : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm ha
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  apply ContinuousLinearMap.ext
  intro z
  simp [perpDerivative, radialAffineDerivative, hv,
    smul_smul, smul_add, neg_smul]
  module

/-- Scaling affine data by a positive common factor leaves the radial image unchanged. -/
theorem blOmega_normalized {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (f : Space n) (B : Space r →L[ℝ] Space n) (hf : W f ≠ 0) (ε : ℝ) :
    blOmega (ContinuousLinearMap.id ℝ (Space n)) (‖W f‖⁻¹ • W f)
      (‖W f‖⁻¹ • W.comp B) ε = blOmega W f B ε := by
  have hmap : angularMap (ContinuousLinearMap.id ℝ (Space n))
      (‖W f‖⁻¹ • W.comp B) (‖W f‖⁻¹ • W f) = angularMap W B f := by
    funext z
    have hs : ‖W f‖⁻¹ • W f + (‖W f‖⁻¹ • W.comp B) z =
        ‖W f‖⁻¹ • W (f + B z) := by simp [smul_add]
    simp only [angularMap, ContinuousLinearMap.id_apply, hs]
    exact normalize_pos_smul _ (inv_pos.mpr (norm_pos_iff.mpr hf))
  simp only [blOmega, hmap]

/-- Pointwise lower bound in the original affine data. The singular values
are those of the actual derivative of radial normalization. -/
theorem geometric_lower_claim_affine {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (f : Space n) (B : Space r →L[ℝ] Space n) (hf : W f ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (geometricClaimConstant r ε * ∏ i : Fin r,
      min 1 ((radialAffineDerivative (W f) (W.comp B)).toLinearMap.singularValues i.val)) ≤
        blOmega W f B ε := by
  have h := geometric_lower_claim (‖W f‖⁻¹ • W f) (‖W f‖⁻¹ • W.comp B)
    (norm_smul_inv_norm hf) hε
  rwa [normalized_perpDerivative _ _ hf, blOmega_normalized W f B hf ε] at h

/-- The normalized map G on the open locus WF ≠ 0. -/
def geometricNormalizedMap {M n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Space M → Space n) (y : Space M) : Space n :=
  ‖W (F y)‖⁻¹ • W (F y)

/-- The derivative used in the claim is the actual derivative of G. -/
theorem geometricNormalizedMap_fderiv {M n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Space M → Space n) (x : Space M) (hF : DifferentiableAt ℝ F x)
    (hf : W (F x) ≠ 0) :
    fderiv ℝ (geometricNormalizedMap W F) x =
      radialAffineDerivative (W (F x)) (W.comp (fderiv ℝ F x)) := by
  have hn : HasFDerivAt (fun y : Space n => ‖y‖⁻¹ • y)
      (radialAffineDerivative (W (F x)) (ContinuousLinearMap.id ℝ (Space n))) (W (F x)) := by
    simpa using hasFDerivAt_normalized_affine (0 : Space n)
      (ContinuousLinearMap.id ℝ (Space n)) (W (F x)) (by simpa using hf)
  have h := hn.comp x (W.hasFDerivAt.comp x hF.hasFDerivAt)
  change fderiv ℝ ((fun y : Space n => ‖y‖⁻¹ • y) ∘ W ∘ F) x = _
  rw [h.fderiv]
  ext z
  simp [radialAffineDerivative, perpDerivative]

/-- The claim inside geometricBound, for an orthonormal parametrization of E.
It requires only differentiability at x and WF(x) ≠ 0, the domain on which
G is defined in the paper. In particular it applies to smooth/polynomial F
and includes all zero singular values. No rank assumption is added. -/
theorem geometricBound_lower_claim {M r n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Space M → Space n) (x : Space M) (hF : DifferentiableAt ℝ F x)
    (hf : W (F x) ≠ 0) (E : Space r →ₗᵢ[ℝ] Space M)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (geometricClaimConstant r ε * ∏ i : Fin r,
      min 1 (((fderiv ℝ (geometricNormalizedMap W F) x).comp
        E.toContinuousLinearMap).toLinearMap.singularValues i.val)) ≤
      blOmega W (F x) ((fderiv ℝ F x).comp E.toContinuousLinearMap) ε := by
  have he : (fderiv ℝ (geometricNormalizedMap W F) x).comp E.toContinuousLinearMap =
      radialAffineDerivative (W (F x))
        (W.comp ((fderiv ℝ F x).comp E.toContinuousLinearMap)) := by
    rw [geometricNormalizedMap_fderiv W F x hF hf]
    ext z
    simp [radialAffineDerivative, perpDerivative]
  rw [he]
  exact geometric_lower_claim_affine W (F x)
    ((fderiv ℝ F x).comp E.toContinuousLinearMap) hf hε

end MultilinearRotationalCurvature
