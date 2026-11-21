/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDefinitions
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Polynomial derivatives, including the polynomial x-normal needed to
apply the algebraic geometric bound on the incidence fibers. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature

def polynomialDifferential {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) • ContinuousLinearMap.proj i

theorem polynomial_eval_hasFDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun y => MvPolynomial.eval y P) (polynomialDifferential P x) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [polynomialDifferential, MvPolynomial.pderiv_C] using hasFDerivAt_const (𝕜 := ℝ) a x
  | add P Q hP hQ =>
    have he : polynomialDifferential (P + Q) x =
        polynomialDifferential P x + polynomialDifferential Q x := by
      apply ContinuousLinearMap.ext
      intro v
      simp [polynomialDifferential, map_add, add_mul, Finset.sum_add_distrib]
    rw [he]
    convert hP.add hQ using 1
    funext z
    exact MvPolynomial.eval_add
  | mul_X P i hP =>
    have he : polynomialDifferential (P * MvPolynomial.X i) x =
        MvPolynomial.eval x P • (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ) +
          x i • polynomialDifferential P x := by
      apply ContinuousLinearMap.ext
      intro v
      simp [polynomialDifferential, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum,
        Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm, apply_ite,
        mul_ite, ite_mul]
    rw [he]
    convert hP.mul ((ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ).hasFDerivAt) using 1
    funext z
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rfl
    all_goals rfl

def jointCoordinates (n : ℕ) : (Space n × Space n) →L[ℝ] ((Fin n ⊕ Fin n) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (Space n) (Space n)))
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (Space n) (Space n))))

@[simp] theorem jointCoordinates_apply {n : ℕ} (z : Space n × Space n) :
    jointCoordinates n z = Sum.elim (fun i => z.1 i) (fun i => z.2 i) := by
  funext i
  cases i <;> rfl

theorem polynomial_xNormal_coordinate {n : ℕ}
    (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) (x y : Space n) (i : Fin n) :
    xNormal (fun z => MvPolynomial.eval (jointCoordinates n z) P) x y i =
      MvPolynomial.eval (jointCoordinates n (x,y)) (MvPolynomial.pderiv (Sum.inl i) P) := by
  classical
  have ha := (jointCoordinates n).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
  have hd := (polynomial_eval_hasFDerivAt P (jointCoordinates n (x,y))).comp x ha
  simp only [Function.comp_def, id_eq] at hd
  rw [xNormal, ← EuclideanSpace.inner_basisFun_real, inner_gradient_left, hd.fderiv]
  simp [polynomialDifferential, jointCoordinates, EuclideanSpace.basisFun_apply,
    _root_.sum_apply, Fintype.sum_sum_type]

end MultilinearRotationalCurvature
