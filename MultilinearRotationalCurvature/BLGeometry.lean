/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLAlgebra
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The geometric quantities in BLInequalityLemma, and injectivity
of its radial parametrization. No version of the BL lemma is assumed. -/
noncomputable section
open Module MeasureTheory
open scoped ENNReal ContDiff
namespace MultilinearRotationalCurvature

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normal together with an injective B gives an injective augmented map. -/
theorem normalAugment_injective (B : D →L[ℝ] E) (v : E)
    (hB : Function.Injective B) (hv : v ∉ B.range) :
    Function.Injective (fun z : ℝ × D => z.1 • v + B z.2) := by
  intro z w h
  change z.1 • v + B z.2 = w.1 • v + B w.2 at h
  have heq : (z.1 - w.1) • v = B (w.2 - z.2) := by
    rw [map_sub, sub_smul, sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using h
  have ht : z.1 - w.1 = 0 := by
    by_contra ht
    apply hv
    apply (B.range.smul_mem_iff ht).mp
    exact ⟨w.2 - z.2, heq.symm⟩
  have ht' : z.1 = w.1 := sub_eq_zero.mp ht
  apply Prod.ext ht'
  apply hB
  rw [ht'] at h
  exact add_left_cancel h

/-- A line through a point of the affine plane meets it only once. -/
theorem affineRay_unique (B : D →L[ℝ] E) (v : E)
    (hB : Function.Injective B) (hv : v ∉ B.range) (x y : D) (t : ℝ)
    (h : v + B x = t • (v + B y)) : t = 1 ∧ x = y := by
  have heq : (1 - t) • v = B (t • y - x) := by
    rw [map_sub, map_smul, sub_smul, one_smul, sub_eq_sub_iff_add_eq_add]
    simpa only [smul_add, add_comm] using h
  have ht : 1 - t = 0 := by
    by_contra ht
    apply hv
    apply (B.range.smul_mem_iff ht).mp
    exact ⟨t • y - x, heq.symm⟩
  have ht' : t = 1 := by linarith
  refine ⟨ht', ?_⟩
  rw [ht', one_smul] at h
  exact hB (add_left_cancel h)

theorem affine_normal_nonzero (B : D →L[ℝ] E) (v : E)
    (hv : v ∉ B.range) (x : D) : v + B x ≠ 0 := by
  intro h
  apply hv
  refine ⟨-x, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- The normalized W-affine-plane parametrization occurring in Ω. -/
def angularMap (W : E →L[ℝ] F) (B : D →L[ℝ] E) (v : E) (x : D) : F :=
  ‖W (v + B x)‖⁻¹ • W (v + B x)

theorem angularMap_injective (W : E →L[ℝ] F) (B : D →L[ℝ] E) (v : E)
    (hW : Function.Injective W) (hB : Function.Injective B) (hv : v ∉ B.range) :
    Function.Injective (angularMap W B v) := by
  intro x y h
  have hnx : ‖W (v + B x)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    exact affine_normal_nonzero B v hv x (hW (by simpa using hz))
  have hprop : W (v + B x) =
      (‖W (v + B x)‖ / ‖W (v + B y)‖) • W (v + B y) := by
    have hh := congrArg (fun z : F => ‖W (v + B x)‖ • z) h
    simpa only [angularMap, smul_smul, mul_inv_cancel₀ hnx, one_smul,
      div_eq_mul_inv] using hh
  have ha : v + B x = (‖W (v + B x)‖ / ‖W (v + B y)‖) • (v + B y) := by
    apply hW
    simpa only [map_smul] using hprop
  exact (affineRay_unique B v hB hv x y _ ha).2

section Quantities
variable {n m : ℕ} (r : Fin m → ℕ)

/-- Parameters carry the usual product topology, including the operator-norm
 topology on each B_k. Here r_k = d_k - 1. -/
abbrev BLParameters := (Fin m → Space n) ×
  (∀ k : Fin m, Space (r k) →L[ℝ] Space n) × ℝ

/-- The augmented linear map whose columns are v,B e₁,…,B e_r. -/
def augmentedMap {r n : ℕ} (v : Space n) (B : Space r →L[ℝ] Space n) :
    WithLp 2 (ℝ × Space r) →L[ℝ] Space n :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp (ContinuousLinearMap.fst ℝ ℝ (Space r)) +
    B.comp (ContinuousLinearMap.snd ℝ ℝ (Space r))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Space r)).toContinuousLinearMap

/-- Q: volume of the vectors Wv,WB e₁,…,WB e_r. The norm
 determinant is the basis-independent norm of their exterior product. -/
def blQ {r n : ℕ} (W : Space n →L[ℝ] Space n) (v : Space n)
    (B : Space r →L[ℝ] Space n) : ℝ :=
  (W.comp (augmentedMap v B)).toLinearMap.normDet

theorem augmentedMap_injective {r n : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) (hB : Function.Injective B) (hv : v ∉ B.range) :
    Function.Injective (augmentedMap v B) := by
  intro x y h
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Space r)).injective
  apply normalAugment_injective B v hB hv
  exact h

/-- Q is positive under exactly the injectivity and normal-separation hypotheses. -/
theorem blQ_pos {r n : ℕ} (W : Space n →L[ℝ] Space n) (v : Space n)
    (B : Space r →L[ℝ] Space n) (hW : Function.Injective W)
    (hB : Function.Injective B) (hv : v ∉ B.range) : 0 < blQ W v B := by
  let A := (W.comp (augmentedMap v B)).toLinearMap
  have hA : Function.Injective A := hW.comp (augmentedMap_injective v B hB hv)
  have hn : A.normDet ≠ 0 := by
    intro hz
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hA)
  exact lt_of_le_of_ne A.normDet_nonneg hn.symm

/-- The angular parametrization is smooth on the entire affine parameter space. -/
theorem angularMap_contDiff {r n : ℕ} (W : Space n →L[ℝ] Space n) (v : Space n)
    (B : Space r →L[ℝ] Space n) (hW : Function.Injective W) (hv : v ∉ B.range) :
    ContDiff ℝ ∞ (angularMap W B v) := by
  have hn (x : Space r) : W (v + B x) ≠ 0 := by
    intro hz
    exact affine_normal_nonzero B v hv x (hW (by simpa using hz))
  have ha : ContDiff ℝ ∞ (fun x => W (v + B x)) :=
    W.contDiff.comp (contDiff_const.add B.contDiff)
  exact ((ha.norm ℝ hn).inv (fun x => norm_ne_zero_iff.mpr (hn x))).smul ha

/-- Ω: W occurs inside the normalization, as defined in the statement.
The set uses the open ε-ball, exactly as in the definition.
`euclideanHausdorffMeasure` supplies the standard Euclidean normalization;
Mathlib's unnormalized `hausdorffMeasure` would introduce a dimension constant. -/
def blOmega {r n : ℕ} (W : Space n →L[ℝ] Space n) (v : Space n)
    (B : Space r →L[ℝ] Space n) (ε : ℝ) : ℝ≥0∞ :=
  Measure.euclideanHausdorffMeasure r (angularMap W B v '' Metric.ball 0 ε)

/-- The admissible parameter set U from BLInequalityLemma. -/
def BLAdmissible (p : Fin m → ℝ) (D : BLParameters (n := n) r) : Prop := by
  classical
  exact 0 < D.2.2 ∧ (∀ k, Function.Injective (D.2.1 k)) ∧
    (∀ k, D.1 k ∉ (D.2.1 k).range) ∧
    ∀ V : Submodule ℝ (Space n),
      (∑ k, if ∃ x : Space (r k), ‖x‖ < D.2.2 ∧
          Metric.infDist (D.1 k + D.2.1 k x) (V : Set (Space n)) < D.2.2 then
        p k * (1 + (finrank ℝ ↥((D.2.1 k).range ⊓ V) : ℝ)) else 0) ≤
          (finrank ℝ V : ℝ)

/-- Statement of the full BLInequalityLemma. The theorem
`MultilinearRotationalCurvature.blInequalityLemma` in `MultilinearRotationalCurvature.BLFinal` proves this proposition. -/
def BLInequalityClaim (p : Fin m → ℝ) : Prop :=
  (∀ k, 0 < p k) → (∑ k, p k * ((r k : ℝ) + 1)) = n →
  ∀ K : Set (BLParameters (n := n) r), IsCompact K → K ⊆ {D | BLAdmissible r p D} →
    ∃ C : ℝ, 0 < C ∧ ∀ D ∈ K, ∀ W : Space n ≃L[ℝ] Space n,
      |W.toLinearEquiv.toLinearMap.det| ≤ C *
        ∏ k, (blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) /
          (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal) ^ (p k)

end Quantities
end MultilinearRotationalCurvature
