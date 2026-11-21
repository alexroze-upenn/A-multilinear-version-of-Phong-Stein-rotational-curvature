/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.PolynomialDifferential
import MultilinearRotationalCurvature.UniformGeometric

/-! Uniform polynomial descriptions of translated incidence fibers. -/
noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature

theorem totalDegree_affine_substitution_le_general {σ τ : Type*}
    (P : MvPolynomial σ ℝ) (Q : σ → MvPolynomial τ ℝ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) :
    (P.eval₂ MvPolynomial.C Q).totalDegree ≤ P.totalDegree := by
  classical
  nth_rw 1 [P.as_sum]
  rw [MvPolynomial.eval₂_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.eval₂_monomial]
  calc
    _ ≤ (d.prod (fun i e => Q i ^ e)).totalDegree := by
      simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff d))
        (d.prod (fun i e => Q i ^ e))
    _ ≤ ∑ i ∈ d.support, (Q i ^ d i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i _
      exact (MvPolynomial.totalDegree_pow _ _).trans (by
        have := Nat.mul_le_mul_right (d i) (hQ i)
        simpa [Nat.mul_comm] using this)
    _ ≤ _ := MvPolynomial.le_totalDegree hd

def fiberSubstitution {n : ℕ} (x c : Space n) :
    (Fin n ⊕ Fin n) → MvPolynomial (Fin n) ℝ :=
  Sum.elim (fun i => MvPolynomial.C (x i))
    (fun i => MvPolynomial.C (c i) + MvPolynomial.X i)

def fiberPolynomial {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) (x c : Space n) :
    MvPolynomial (Fin n) ℝ := P.eval₂ MvPolynomial.C (fiberSubstitution x c)

theorem fiberPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (x c u : Space n) :
    MvPolynomial.eval (fun i => u i) (fiberPolynomial P x c) =
      MvPolynomial.eval (jointCoordinates n (x,c+u)) P := by
  change MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => u i)
      (P.eval₂ MvPolynomial.C (fiberSubstitution x c)) = _
  rw [← MvPolynomial.eval₂_assoc]
  change MvPolynomial.eval₂ (RingHom.id ℝ) _ P = MvPolynomial.eval₂ (RingHom.id ℝ) _ P
  congr 1
  funext i
  cases i <;> simp [fiberSubstitution, jointCoordinates_apply]

theorem fiberPolynomial_degree_le {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (x c : Space n) : (fiberPolynomial P x c).totalDegree ≤ P.totalDegree := by
  apply totalDegree_affine_substitution_le_general
  intro i
  cases i with
  | inl i => simp [fiberSubstitution]
  | inr i => exact (MvPolynomial.totalDegree_add _ _).trans (by simp)

def fiberNormalPolynomials {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (x c : Space n) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  fiberPolynomial (MvPolynomial.pderiv (Sum.inl i) P) x c

theorem fiberNormalPolynomials_eval {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (x c u : Space n) :
    polynomialSystem (fiberNormalPolynomials P x c) u =
      xNormal (fun z => MvPolynomial.eval (jointCoordinates n z) P) x (c+u) := by
  ext i
  exact (fiberPolynomial_eval _ x c u).trans (polynomial_xNormal_coordinate P x (c+u) i).symm

def fiberDegreeBudget {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) : ℕ :=
  P.totalDegree + ∑ i, (MvPolynomial.pderiv (Sum.inl i) P).totalDegree + 2

theorem fiberDegreeBudget_bound {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (x c : Space n) :
    graphDegreeBudget (fun _ : Fin 1 => fiberPolynomial P x c)
      (fiberNormalPolynomials P x c) ≤ fiberDegreeBudget P := by
  unfold graphDegreeBudget affineDegreeBudget fiberDegreeBudget
  simp only [Fin.sum_univ_one]
  apply Nat.add_le_add_right
  exact Nat.add_le_add (fiberPolynomial_degree_le P x c)
    (Finset.sum_le_sum (fun i _ => fiberPolynomial_degree_le _ x c))

end MultilinearRotationalCurvature
