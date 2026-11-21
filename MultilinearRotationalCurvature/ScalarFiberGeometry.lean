/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.FiberPolynomials
import MultilinearRotationalCurvature.LocalDerivatives

/-! Scalar incidence equations as one-component polynomial systems. -/
noncomputable section
open Module
namespace MultilinearRotationalCurvature

def scalarEmbedding : ℝ →L[ℝ] Space 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ))

@[simp] theorem scalarEmbedding_apply (t : ℝ) (i : Fin 1) : scalarEmbedding t i = t := rfl

theorem scalarEmbedding_injective : Function.Injective scalarEmbedding := by
  intro s t h
  exact congrArg (fun v : Space 1 => v 0) h

theorem scalarEmbedding_surjective : Function.Surjective scalarEmbedding := by
  intro v
  refine ⟨v 0, ?_⟩
  ext i
  rw [Fin.eq_zero i]
  rfl

theorem scalarFunctional_surjective_iff {N : ℕ} (L : Space N →L[ℝ] ℝ) :
    Function.Surjective L ↔ L ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨u, hu⟩ := h 1
    rw [hz] at hu
    norm_num at hu
  · intro hL
    have hn : ∃ u, L u ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hL
      apply ContinuousLinearMap.ext
      intro u
      exact hn u
    obtain ⟨u, hu⟩ := hn
    intro t
    refine ⟨(t / L u) • u, ?_⟩
    simp only [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ t hu

theorem scalarEmbedding_comp_surjective_iff {N : ℕ} (L : Space N →L[ℝ] ℝ) :
    Function.Surjective (scalarEmbedding.comp L) ↔ L ≠ 0 := by
  rw [← scalarFunctional_surjective_iff]
  constructor
  · intro h t
    obtain ⟨u, hu⟩ := h (scalarEmbedding t)
    exact ⟨u, scalarEmbedding_injective hu⟩
  · intro h
    exact scalarEmbedding_surjective.comp h

theorem polynomialSystem_scalar {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    polynomialSystem (fun _ : Fin 1 => P) =
      fun u => scalarEmbedding (MvPolynomial.eval (fun i => u i) P) := by
  funext u
  ext i
  rfl

theorem fderiv_const_add {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : Space N → G) (c u : Space N) (hF : DifferentiableAt ℝ F (c+u)) :
    fderiv ℝ (fun v => F (c+v)) u = fderiv ℝ F (c+u) := by
  have h := hF.hasFDerivAt.comp u ((hasFDerivAt_id u).const_add c)
  convert h.fderiv using 1 <;> first | rfl | simp only [ContinuousLinearMap.comp_id]

theorem scalarEmbedding_fderiv {N : ℕ} (f : Space N → ℝ) (u : Space N)
    (hf : DifferentiableAt ℝ f u) :
    fderiv ℝ (fun v => scalarEmbedding (f v)) u = scalarEmbedding.comp (fderiv ℝ f u) :=
  (scalarEmbedding.hasFDerivAt.comp u hf.hasFDerivAt).fderiv

theorem mem_regularZeroSet_scalar {N : ℕ} (f : Space N → ℝ) (u : Space N)
    (hf : DifferentiableAt ℝ f u) (hz : f u = 0) (hd : fderiv ℝ f u ≠ 0) :
    u ∈ regularZeroSet (fun v => scalarEmbedding (f v)) := by
  refine ⟨by simp only [hz, map_zero], ?_⟩
  rw [scalarEmbedding_fderiv f u hf]
  exact (scalarEmbedding_comp_surjective_iff _).mpr hd

theorem regularTangent_scalar {N : ℕ} (f : Space N → ℝ) (u : Space N)
    (hf : DifferentiableAt ℝ f u) :
    regularTangent (fun v => scalarEmbedding (f v)) u = (fderiv ℝ f u).ker := by
  unfold regularTangent
  rw [scalarEmbedding_fderiv f u hf]
  ext v
  change scalarEmbedding ((fderiv ℝ f u) v) = 0 ↔ (fderiv ℝ f u) v = 0
  constructor
  · intro h
    apply scalarEmbedding_injective
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

end MultilinearRotationalCurvature
