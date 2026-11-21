/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-! The paper-specific Jacobian computation for the normalized affine map. -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Module
open scoped InnerProductSpace
namespace MultilinearRotationalCurvature

abbrev PairSpace (r : ℕ) := WithLp 2 (ℝ × Space r)

def pairBasis (r : ℕ) : OrthonormalBasis (Fin 1 ⊕ Fin r) ℝ (PairSpace r) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin r) ℝ)

@[simp] theorem pairBasis_inl (r : ℕ) (i : Fin 1) :
    pairBasis r (Sum.inl i) = WithLp.toLp 2 (1, (0 : Space r)) := by
  unfold pairBasis
  rw [OrthonormalBasis.prod_apply]
  simp

@[simp] theorem pairBasis_inr (r : ℕ) (i : Fin r) :
    pairBasis r (Sum.inr i) =
      WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin r) ℝ i) := by
  unfold pairBasis
  rw [OrthonormalBasis.prod_apply]
  simp

@[simp] theorem pairBasis_repr_inl {r : ℕ} (z : PairSpace r) (i : Fin 1) :
    (pairBasis r).repr z (Sum.inl i) = z.fst := by
  rw [OrthonormalBasis.repr_apply_apply, pairBasis_inl]
  simp [WithLp.prod_inner_apply]

@[simp] theorem pairBasis_repr_inr {r : ℕ} (z : PairSpace r) (i : Fin r) :
    (pairBasis r).repr z (Sum.inr i) = z.snd i := by
  rw [OrthonormalBasis.repr_apply_apply, pairBasis_inr]
  simp [WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

@[simp] theorem augmentedMap_apply {r n : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) (z : PairSpace r) :
    augmentedMap v B z = z.fst • v + B z.snd := rfl

/-- A shear adding a multiple of the first coordinate to the tail. -/
def lowerShear {r : ℕ} (x : Space r) : PairSpace r →ₗ[ℝ] PairSpace r where
  toFun z := WithLp.toLp 2 (z.fst, z.snd + z.fst • x)
  map_add' z w := by
    apply WithLp.ofLp_injective
    ext <;> simp [add_smul] <;> abel
  map_smul' a z := by
    apply WithLp.ofLp_injective
    ext <;> simp [smul_add, smul_smul]

/-- A shear adding a linear functional of the tail to the first coordinate. -/
def upperShear {r : ℕ} (φ : Space r →ₗ[ℝ] ℝ) : PairSpace r →ₗ[ℝ] PairSpace r where
  toFun z := WithLp.toLp 2 (z.fst + φ z.snd, z.snd)
  map_add' z w := by
    apply WithLp.ofLp_injective
    ext <;> simp <;> abel
  map_smul' a z := by
    apply WithLp.ofLp_injective
    ext <;> simp [smul_add, smul_eq_mul, mul_add]

@[simp] theorem lowerShear_apply {r : ℕ} (x : Space r) (z : PairSpace r) :
    lowerShear x z = WithLp.toLp 2 (z.fst, z.snd + z.fst • x) := rfl

@[simp] theorem upperShear_apply {r : ℕ} (φ : Space r →ₗ[ℝ] ℝ) (z : PairSpace r) :
    upperShear φ z = WithLp.toLp 2 (z.fst + φ z.snd, z.snd) := rfl

theorem lowerShear_det {r : ℕ} (x : Space r) : (lowerShear x).det = 1 := by
  rw [← LinearMap.det_toMatrix (pairBasis r).toBasis]
  have hm : LinearMap.toMatrix (pairBasis r).toBasis (pairBasis r).toBasis (lowerShear x) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (Matrix.of fun i (_ : Fin 1) => (x i : ℝ)) (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        Matrix.fromBlocks, Matrix.of_apply, Matrix.one_apply]
    all_goals exact Subsingleton.elim _ _
  rw [hm, Matrix.det_fromBlocks_zero₁₂]
  simp

theorem upperShear_det {r : ℕ} (φ : Space r →ₗ[ℝ] ℝ) : (upperShear φ).det = 1 := by
  rw [← LinearMap.det_toMatrix (pairBasis r).toBasis]
  have hm : LinearMap.toMatrix (pairBasis r).toBasis (pairBasis r).toBasis (upperShear φ) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.of fun (_ : Fin 1) i => φ (EuclideanSpace.basisFun (Fin r) ℝ i)) 0
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        Matrix.fromBlocks, Matrix.of_apply, Matrix.one_apply]
    all_goals exact Subsingleton.elim _ _
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- Adding a vector in the span of B to the first column preserves its volume. -/
theorem augmented_normDet_translate {r n : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) (x : Space r) :
    (augmentedMap (v + B x) B).toLinearMap.normDet =
      (augmentedMap v B).toLinearMap.normDet := by
  have heq : (augmentedMap (v + B x) B).toLinearMap =
      (augmentedMap v B).toLinearMap.comp (lowerShear x) := by
    ext z
    simp only [ContinuousLinearMap.coe_coe, augmentedMap_apply, LinearMap.comp_apply,
      lowerShear_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add, map_smul, smul_add]
    abel
  rw [heq, LinearMap.normDet_comp_of_finrank_eq _ _ rfl,
    LinearMap.normDet_eq_abs_det, lowerShear_det, abs_one, mul_one]

/-- Removing arbitrary multiples of the first column from all other columns
preserves their joint volume. -/
theorem augmented_normDet_add_normal {r n : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) (φ : Space r →L[ℝ] ℝ) :
    (augmentedMap v (B + φ.smulRight v)).toLinearMap.normDet =
      (augmentedMap v B).toLinearMap.normDet := by
  have heq : (augmentedMap v (B + φ.smulRight v)).toLinearMap =
      (augmentedMap v B).toLinearMap.comp (upperShear φ.toLinearMap) := by
    ext z
    simp only [ContinuousLinearMap.coe_coe, augmentedMap_apply, LinearMap.comp_apply,
      upperShear_apply, WithLp.toLp_fst, WithLp.toLp_snd, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, add_smul]
    abel
  rw [heq, LinearMap.normDet_comp_of_finrank_eq _ _ rfl,
    LinearMap.normDet_eq_abs_det, upperShear_det, abs_one, mul_one]

/-- Volume splits off an orthogonal first column. -/
theorem augmented_normDet_orthogonal {r n : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) (hvB : ∀ x, ⟪v, B x⟫_ℝ = 0) :
    (augmentedMap v B).toLinearMap.normDet = ‖v‖ * B.toLinearMap.normDet := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hm : Matrix.gram ℝ (fun i => (augmentedMap v B).toLinearMap (pairBasis r i)) =
      Matrix.fromBlocks (‖v‖ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        (Matrix.gram ℝ (fun i => B.toLinearMap (b i))) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.gram, Matrix.fromBlocks, Matrix.smul_apply, Matrix.one_apply,
        hvB, real_inner_comm, real_inner_self_eq_norm_sq]
    all_goals try simp [b]
    intro h
    exact False.elim (h (Subsingleton.elim _ _))
  have haug := (augmentedMap v B).toLinearMap.normDet_sq_eq_det_gram (pairBasis r)
  have hB := B.toLinearMap.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at haug hB
  have hs : (augmentedMap v B).toLinearMap.normDet ^ 2 =
      ‖v‖ ^ 2 * B.toLinearMap.normDet ^ 2 := by
    rw [haug, hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
    simpa only [Fintype.card_fin, pow_one, Matrix.det_one, mul_one] using
      congrArg (fun t : ℝ => ‖v‖ ^ 2 * t) hB.symm
  apply (sq_eq_sq₀ (augmentedMap v B).toLinearMap.normDet_nonneg
    (mul_nonneg (norm_nonneg _) B.toLinearMap.normDet_nonneg)).mp
  simpa only [mul_pow] using hs

/-- The part of C perpendicular to the nonzero radial vector s. -/
def perpDerivative {r n : ℕ} (s : Space n) (C : Space r →L[ℝ] Space n) :
    Space r →L[ℝ] Space n :=
  C + ((-(‖s‖ ^ 2)⁻¹) • ((innerSL ℝ s).comp C)).smulRight s

/-- Derivative of normalization composed with an affine map. -/
def radialAffineDerivative {r n : ℕ} (s : Space n) (C : Space r →L[ℝ] Space n) :
    Space r →L[ℝ] Space n := ‖s‖⁻¹ • perpDerivative s C

theorem perpDerivative_orthogonal {r n : ℕ} (s : Space n)
    (C : Space r →L[ℝ] Space n) (hs : s ≠ 0) (u : Space r) :
    ⟪s, perpDerivative s C u⟫_ℝ = 0 := by
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  simp only [perpDerivative, add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    _ = ⟪s, C u⟫_ℝ * (1 - (‖s‖ ^ 2)⁻¹ * ‖s‖ ^ 2) := by ring
    _ = 0 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hn)]; ring

theorem hasFDerivAt_normalized_affine {r n : ℕ} (a : Space n)
    (C : Space r →L[ℝ] Space n) (x : Space r) (hx : a + C x ≠ 0) :
    HasFDerivAt (fun y => ‖a + C y‖⁻¹ • (a + C y))
      (radialAffineDerivative (a + C x) C) x := by
  let s := a + C x
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf : HasFDerivAt (fun y => a + C y) C x := C.hasFDerivAt.const_add a
  have hsq := (hf.norm_sq).sqrt (pow_ne_zero 2 hn)
  have hnorm : HasFDerivAt (fun y => ‖a + C y‖)
      (‖s‖⁻¹ • ((innerSL ℝ s).comp C)) x := by
    convert hsq using 1
    · ext y
      simp
    · apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), smul_eq_mul, two_smul, _root_.add_apply]
      dsimp [s]
      field_simp
      ring
  have hinv := (hasDerivAt_inv hn).comp_hasFDerivAt x hnorm
  have hfinal := hinv.smul hf
  convert hfinal using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro u
    simp only [radialAffineDerivative, perpDerivative, add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_add, smul_smul]
    dsimp [s]
    module

/-- The radial Jacobian is the augmented volume divided by the (r+1)-st
power of the radial length. This is the paper-specific Jacobian identity. -/
theorem radialAffineDerivative_normDet {r n : ℕ} (a : Space n)
    (C : Space r →L[ℝ] Space n) (x : Space r) (hx : a + C x ≠ 0) :
    (radialAffineDerivative (a + C x) C).toLinearMap.normDet =
      (augmentedMap a C).toLinearMap.normDet / ‖a + C x‖ ^ (r + 1) := by
  let s := a + C x
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hQ : (augmentedMap a C).toLinearMap.normDet =
      ‖s‖ * (perpDerivative s C).toLinearMap.normDet := calc
    _ = (augmentedMap s C).toLinearMap.normDet :=
      (augmented_normDet_translate a C x).symm
    _ = (augmentedMap s (perpDerivative s C)).toLinearMap.normDet :=
      (augmented_normDet_add_normal s C
        ((-(‖s‖ ^ 2)⁻¹) • ((innerSL ℝ s).comp C))).symm
    _ = _ := augmented_normDet_orthogonal s (perpDerivative s C)
      (perpDerivative_orthogonal s C hx)
  change (‖s‖⁻¹ • (perpDerivative s C).toLinearMap).normDet =
    (augmentedMap a C).toLinearMap.normDet / ‖s‖ ^ (r + 1)
  rw [LinearMap.normDet_smul]
  simp only [norm_inv, norm_norm, finrank_euclideanSpace_fin, inv_pow]
  rw [hQ, pow_succ]
  field_simp [hn]

/-- Jacobian of the angular map, in the notation of the manuscript. -/
theorem angularMap_jacobian {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n) (x : Space r)
    (hx : W (v + B x) ≠ 0) :
    (fderiv ℝ (angularMap W B v) x).toLinearMap.normDet =
      blQ W v B / ‖W (v + B x)‖ ^ (r + 1) := by
  have hf : angularMap W B v =
      fun y => ‖W v + W.comp B y‖⁻¹ • (W v + W.comp B y) := by
    funext y
    simp [angularMap, map_add]
  have hx' : W v + W.comp B x ≠ 0 := by
    simpa only [map_add, ContinuousLinearMap.comp_apply] using hx
  have haug : augmentedMap (W v) (W.comp B) = W.comp (augmentedMap v B) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [augmentedMap_apply, ContinuousLinearMap.comp_apply, map_add, map_smul]
  rw [hf, (hasFDerivAt_normalized_affine (W v) (W.comp B) x hx').fderiv,
    radialAffineDerivative_normDet (W v) (W.comp B) x hx', haug]
  simp only [blQ, map_add, ContinuousLinearMap.comp_apply]

/-- The perpendicular derivative is literally an orthogonal projection composed with C. -/
theorem perpDerivative_eq_projection {r n : ℕ} (s : Space n)
    (C : Space r →L[ℝ] Space n) :
    perpDerivative s C = (Submodule.span ℝ {s})ᗮ.starProjection.comp C := by
  apply ContinuousLinearMap.ext
  intro u
  rw [Submodule.starProjection_orthogonal]
  simp only [perpDerivative, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, innerSL_apply_apply]
  rw [Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_eq_mul_inv]
  module

theorem perpDerivative_norm_le {r n : ℕ} (s : Space n)
    (C : Space r →L[ℝ] Space n) : ‖perpDerivative s C‖ ≤ ‖C‖ := by
  rw [perpDerivative_eq_projection]
  calc
    _ ≤ ‖(Submodule.span ℝ {s})ᗮ.starProjection‖ * ‖C‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖C‖ := mul_le_mul_of_nonneg_right
      (Submodule.starProjection_norm_le _) (norm_nonneg C)
    _ = _ := one_mul _

theorem radialAffineDerivative_norm_le {r n : ℕ} (s : Space n)
    (C : Space r →L[ℝ] Space n) :
    ‖radialAffineDerivative s C‖ ≤ ‖s‖⁻¹ * ‖C‖ := by
  rw [radialAffineDerivative, norm_smul, norm_inv, norm_norm]
  exact mul_le_mul_of_nonneg_left (perpDerivative_norm_le s C) (inv_nonneg.mpr (norm_nonneg s))

end MultilinearRotationalCurvature
