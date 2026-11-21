/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.ScalarFiberGeometry
import MultilinearRotationalCurvature.FiberMeasure

/-! Identification of translated polynomial fibers with incidence geometry. -/
noncomputable section
open scoped ContDiff
namespace MultilinearRotationalCurvature
variable {n : ℕ} {π : Space n × Space n → ℝ}

theorem polynomial_representation (hπ : IsPolynomial π) :
    ∃ P : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      π = fun z => MvPolynomial.eval (jointCoordinates n z) P := by
  obtain ⟨P, hP⟩ := hπ
  refine ⟨P, funext fun z => ?_⟩
  simpa only [jointCoordinates_apply] using hP z.1 z.2

theorem fiberSystem_eq (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hP : π = fun z => MvPolynomial.eval (jointCoordinates n z) P) (x c : Space n) :
    polynomialSystem (fun _ : Fin 1 => fiberPolynomial P x c) =
      fun u => scalarEmbedding (π (x,c+u)) := by
  rw [polynomialSystem_scalar]
  funext u
  rw [fiberPolynomial_eval, hP]

theorem fiberNormal_eq (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hP : π = fun z => MvPolynomial.eval (jointCoordinates n z) P) (x c : Space n) :
    polynomialSystem (fiberNormalPolynomials P x c) = fun u => xNormal π x (c+u) := by
  funext u
  rw [fiberNormalPolynomials_eval, hP]

theorem fiberNormal_fderiv (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hP : π = fun z => MvPolynomial.eval (jointCoordinates n z) P) (x c u : Space n) :
    fderiv ℝ (polynomialSystem (fiberNormalPolynomials P x c)) u =
      fderiv ℝ (fun v => xNormal π x v) (c+u) := by
  rw [fiberNormal_eq P hP]
  exact fderiv_comp_add_left c

theorem translated_section_differentiable (hπ : IsPolynomial π) (x c u : Space n) :
    DifferentiableAt ℝ (fun v => π (x,c+v)) u := by
  exact ((hπ.contDiff.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))).differentiable
    (by simp)).differentiableAt

theorem mem_regularZeroSet_fiber (hπ : IsPolynomial π)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hP : π = fun z => MvPolynomial.eval (jointCoordinates n z) P) (x c u : Space n)
    (hu : c+u ∈ regularFiber π x) :
    u ∈ regularZeroSet (polynomialSystem (fun _ : Fin 1 => fiberPolynomial P x c)) := by
  rw [fiberSystem_eq P hP]
  apply mem_regularZeroSet_scalar _ u (translated_section_differentiable hπ x c u) hu.1
  rw [show fderiv ℝ (fun v => π (x,c+v)) u = fderiv ℝ (fun v => π (x,v)) (c+u) from
    fderiv_comp_add_left (f := fun v => π (x,v)) c]
  exact (yDifferential_ne_zero_iff π x (c+u)).mp hu.2.1

theorem regularTangent_fiber (hπ : IsPolynomial π)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hP : π = fun z => MvPolynomial.eval (jointCoordinates n z) P) (x c u : Space n) :
    regularTangent (polynomialSystem (fun _ : Fin 1 => fiberPolynomial P x c)) u =
      (yDifferential π x (c+u)).ker := by
  rw [fiberSystem_eq P hP, regularTangent_scalar _ u
    (translated_section_differentiable hπ x c u)]
  rw [show fderiv ℝ (fun v => π (x,c+v)) u = fderiv ℝ (fun v => π (x,v)) (c+u) from
    fderiv_comp_add_left (f := fun v => π (x,v)) c]
  rfl
end MultilinearRotationalCurvature
