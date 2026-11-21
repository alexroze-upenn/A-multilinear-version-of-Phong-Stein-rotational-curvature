/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.PolynomialDifferential
import MultilinearRotationalCurvature.FrameTransport
import MultilinearRotationalCurvature.LocalBase

/-! Continuity of the derivatives and of the chosen tangent directions. -/
noncomputable section
open Module
open scoped InnerProductSpace Topology ContDiff
namespace MultilinearRotationalCurvature

theorem fderiv_right_section {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Space n × Space n → G) (x y : Space n)
    (hf : DifferentiableAt ℝ f (x,y)) :
    fderiv ℝ (fun z => f (x,z)) y =
      (fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inr ℝ (Space n) (Space n)) := by
  exact (hf.hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y))).fderiv

theorem IsPolynomial.xNormal_coordinate {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (i : Fin n) :
    IsPolynomial (fun z : Space n × Space n => xNormal π z.1 z.2 i) := by
  obtain ⟨P, hP⟩ := hπ
  have he : π = fun z => MvPolynomial.eval (jointCoordinates n z) P :=
    funext (fun z => by simpa only [jointCoordinates_apply] using hP z.1 z.2)
  refine ⟨MvPolynomial.pderiv (Sum.inl i) P, ?_⟩
  intro x y
  rw [he]
  simpa only [jointCoordinates_apply] using polynomial_xNormal_coordinate P x y i

theorem IsPolynomial.joint_xNormal_contDiff {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) : ContDiff ℝ ∞ (fun z : Space n × Space n => xNormal π z.1 z.2) :=
  (contDiff_piLp 2).mpr (fun i => (hπ.xNormal_coordinate i).contDiff)

def jointYNormal {n : ℕ} (π : Space n × Space n → ℝ) (z : Space n × Space n) : Space n :=
  gradient (fun y => π (z.1,y)) z.2

theorem jointYNormal_inner {n : ℕ} (π : Space n × Space n → ℝ)
    (z : Space n × Space n) (v : Space n) :
    inner ℝ (jointYNormal π z) v = yDifferential π z.1 z.2 v :=
  inner_gradient_left

theorem jointYNormal_ne_zero {n : ℕ} (π : Space n × Space n → ℝ)
    (z : Space n × Space n) (ha : yDifferential π z.1 z.2 ≠ 0) : jointYNormal π z ≠ 0 := by
  intro hz
  apply ha
  apply LinearMap.ext
  intro v
  simpa only [hz, inner_zero_left, LinearMap.zero_apply] using (jointYNormal_inner π z v).symm

theorem IsPolynomial.continuous_y_fderiv {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) :
    Continuous (fun z : Space n × Space n => fderiv ℝ (fun y => π (z.1,y)) z.2) := by
  have he : (fun z : Space n × Space n => fderiv ℝ (fun y => π (z.1,y)) z.2) =
      fun z => (fderiv ℝ π z).comp (ContinuousLinearMap.inr ℝ (Space n) (Space n)) := by
    funext z
    exact fderiv_right_section π z.1 z.2
      ((hπ.contDiff.differentiable (by simp)).differentiableAt)
  rw [he]
  exact (hπ.contDiff.continuous_fderiv (by simp)).clm_comp continuous_const

theorem IsPolynomial.continuous_jointYNormal {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) : Continuous (jointYNormal π) :=
  (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hπ.continuous_y_fderiv

theorem IsPolynomial.continuous_mixed_fderiv {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) :
    Continuous (fun z : Space n × Space n => fderiv ℝ (fun y => xNormal π z.1 y) z.2) := by
  have he : (fun z : Space n × Space n => fderiv ℝ (fun y => xNormal π z.1 y) z.2) =
      fun z => (fderiv ℝ (fun z : Space n × Space n => xNormal π z.1 z.2) z).comp
        (ContinuousLinearMap.inr ℝ (Space n) (Space n)) := by
    funext z
    exact fderiv_right_section _ z.1 z.2
      ((hπ.joint_xNormal_contDiff.differentiable (by simp)).differentiableAt)
  rw [he]
  exact (hπ.joint_xNormal_contDiff.continuous_fderiv (by simp)).clm_comp continuous_const

def unitYNormal {n : ℕ} (π : Space n × Space n → ℝ) (z : Space n × Space n) : Space n :=
  ‖jointYNormal π z‖⁻¹ • jointYNormal π z

theorem unitYNormal_norm {n : ℕ} (π : Space n × Space n → ℝ) (z : Space n × Space n)
    (ha : yDifferential π z.1 z.2 ≠ 0) : ‖unitYNormal π z‖ = 1 :=
  norm_smul_inv_norm (jointYNormal_ne_zero π z ha)

theorem IsPolynomial.continuousAt_unitYNormal {n : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (z : Space n × Space n) (ha : yDifferential π z.1 z.2 ≠ 0) :
    ContinuousAt (unitYNormal π) z :=
  ((hπ.continuous_jointYNormal.continuousAt.norm).inv₀
    (norm_ne_zero_iff.mpr (jointYNormal_ne_zero π z ha))).smul
      hπ.continuous_jointYNormal.continuousAt

def localTangentFrame {n r : ℕ} (π : Space n × Space n → ℝ)
    (z₀ z : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n) : Space r →ₗᵢ[ℝ] Space n :=
  transportedFrame (unitYNormal π z₀) (unitYNormal π z) U

theorem unitYNormal_inner_frame {n r : ℕ} (π : Space n × Space n → ℝ)
    (z₀ : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (hU : ∀ v, U v ∈ (yDifferential π z₀.1 z₀.2).ker) (v : Space r) :
    inner ℝ (unitYNormal π z₀) (U v) = 0 := by
  simp only [unitYNormal, inner_smul_left, jointYNormal_inner]
  simp [show yDifferential π z₀.1 z₀.2 (U v) = 0 from hU v]

theorem localTangentFrame_self {n r : ℕ} (π : Space n × Space n → ℝ)
    (z₀ : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (hU : ∀ v, U v ∈ (yDifferential π z₀.1 z₀.2).ker) :
    localTangentFrame π z₀ z₀ U = U :=
  transportedFrame_self _ U (unitYNormal_inner_frame π z₀ U hU)

theorem localTangentFrame_tangent {n r : ℕ} (π : Space n × Space n → ℝ)
    (z₀ z : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (ha₀ : yDifferential π z₀.1 z₀.2 ≠ 0) (ha : yDifferential π z.1 z.2 ≠ 0)
    (hU : ∀ v, U v ∈ (yDifferential π z₀.1 z₀.2).ker)
    (hs : unitYNormal π z₀ + unitYNormal π z ≠ 0) (v : Space r) :
    localTangentFrame π z₀ z U v ∈ (yDifferential π z.1 z.2).ker := by
  have hi := transportedFrame_tangent _ _ U (unitYNormal_norm π z₀ ha₀)
    (unitYNormal_norm π z ha) hs (unitYNormal_inner_frame π z₀ U hU) v
  have hc : (‖jointYNormal π z‖⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (jointYNormal_ne_zero π z ha))
  change yDifferential π z.1 z.2 _ = 0
  rw [← jointYNormal_inner]
  change inner ℝ (unitYNormal π z) (localTangentFrame π z₀ z U v) = 0 at hi
  simp only [unitYNormal, inner_smul_left, conj_trivial] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc


theorem IsPolynomial.continuousAt_localTangentFrame {n r : ℕ}
    {π : Space n × Space n → ℝ} (hπ : IsPolynomial π)
    (z₀ : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (ha : yDifferential π z₀.1 z₀.2 ≠ 0) :
    ContinuousAt (fun z => (localTangentFrame π z₀ z U).toContinuousLinearMap) z₀ := by
  have hn : unitYNormal π z₀ ≠ 0 := by
    have hnorm := unitYNormal_norm π z₀ ha
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hs : unitYNormal π z₀ + unitYNormal π z₀ ≠ 0 := by
    rw [← two_smul ℝ (unitYNormal π z₀)]
    exact smul_ne_zero (by norm_num) hn
  exact (continuousAt_transportedFrame _ _ U hs).comp
    (hπ.continuousAt_unitYNormal z₀ ha)

end MultilinearRotationalCurvature
