/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphSpherePatch

/-! Polynomial equations and coefficient-uniform degree bounds for graph patches. -/
noncomputable section
open Module
open scoped BigOperators
namespace MultilinearRotationalCurvature

def graphVariableX (N n : ℕ) (i : Fin N) : MvPolynomial (Fin (N+n)) ℝ :=
  MvPolynomial.C 2 * MvPolynomial.X (Fin.castAdd n i)
def graphVariableY (N n : ℕ) (j : Fin n) : MvPolynomial (Fin (N+n)) ℝ :=
  MvPolynomial.C 2 * MvPolynomial.X (Fin.natAdd N j)
def graphPullback {N n : ℕ} (P : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin (N+n)) ℝ :=
  P.eval₂ MvPolynomial.C (graphVariableX N n)

theorem graphVariableX_degree (N n : ℕ) (i : Fin N) :
    (graphVariableX N n i).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

theorem graphVariableY_degree (N n : ℕ) (i : Fin n) :
    (graphVariableY N n i).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

theorem graphPullback_degree {N n : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    (graphPullback (n := n) P).totalDegree ≤ affineDegreeBudget P :=
  affineDegreeBudget_spec P _ (graphVariableX_degree N n)

theorem graphPullback_eval {N n : ℕ} (P : MvPolynomial (Fin N) ℝ) (z : Space (N+n)) :
    MvPolynomial.eval (fun i => z i) (graphPullback P) =
      MvPolynomial.eval (fun i => ((2:ℝ) • graphX N n z) i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [graphPullback]
  | add P R hP hR => simpa [graphPullback] using congrArg₂ (·+·) hP hR
  | mul_X P i hP =>
    simpa [graphPullback, graphVariableX, graphX] using
      (congrArg (fun t : ℝ => t * (2 * z (Fin.castAdd n i))) hP)

/-- Polynomial representatives of WF(2x). W enters only through coefficients. -/
def graphWF {N n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (i : Fin n) : MvPolynomial (Fin (N+n)) ℝ :=
  ∑ k, MvPolynomial.C ((W (EuclideanSpace.basisFun (Fin n) ℝ k)) i) * graphPullback (F k)

theorem graphWF_eval {N n : ℕ} (W : Space n →L[ℝ] Space n)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (z : Space (N+n)) (i : Fin n) :
    MvPolynomial.eval (fun j => z j) (graphWF W F i) =
      W (polynomialSystem F ((2:ℝ) • graphX N n z)) i := by
  have h := congrArg (fun a : Space n => W a i)
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (polynomialSystem F ((2:ℝ) • graphX N n z)))
  simpa [graphWF, MvPolynomial.eval_sum, graphPullback_eval, polynomialSystem, map_sum,
    map_smul, mul_comm] using h

def graphPatchPolynomials {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (W : Space n →L[ℝ] Space n) (j : Fin n) :
    Fin (q+n) → MvPolynomial (Fin (N+n)) ℝ :=
  Fin.append (fun i => graphPullback (P i)) (fun i => if i=j then
    (∑ k, graphVariableY N n k ^ 2) - MvPolynomial.C 1 else
    graphVariableY N n j * graphWF W F i - graphVariableY N n i * graphWF W F j)

def graphDegreeBudget {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) : ℕ :=
  (∑ i, affineDegreeBudget (P i)) + (∑ j, affineDegreeBudget (F j)) + 2

/-- Every graph equation has bounded degree independently of W and the patch. -/
theorem graphPatch_degree_bound {N q n : ℕ} (P : Fin q → MvPolynomial (Fin N) ℝ)
    (F : Fin n → MvPolynomial (Fin N) ℝ) (W : Space n →L[ℝ] Space n) (j : Fin n)
    (i : Fin (q+n)) : (graphPatchPolynomials P F W j i).totalDegree ≤ graphDegreeBudget P F := by
  have hF (k : Fin n) : affineDegreeBudget (F k) ≤ ∑ l, affineDegreeBudget (F l) :=
    Finset.single_le_sum (f := fun l => affineDegreeBudget (F l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hW (k : Fin n) : (graphWF W F k).totalDegree ≤ ∑ l, affineDegreeBudget (F l) := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l _
    exact ((MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_C, zero_add]; exact graphPullback_degree _)).trans (hF l)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [graphPatchPolynomials, Fin.append_left]
    have hP : affineDegreeBudget (P k) ≤ ∑ l, affineDegreeBudget (P l) :=
      Finset.single_le_sum (f := fun l => affineDegreeBudget (P l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    exact (graphPullback_degree _).trans (by unfold graphDegreeBudget; omega)
  · simp only [graphPatchPolynomials, Fin.append_right]
    split_ifs
    · apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
      apply (MvPolynomial.totalDegree_finsetSum_le (d := 2) ?_).trans
      · unfold graphDegreeBudget; omega
      · intro l _
        exact (MvPolynomial.totalDegree_pow _ _).trans (by have := graphVariableY_degree N n l; omega)
    · apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      all_goals
        apply (MvPolynomial.totalDegree_mul _ _).trans
        have := graphVariableY_degree N n j
        have := graphVariableY_degree N n k
        have := hW k
        have := hW j
        unfold graphDegreeBudget
        omega

end MultilinearRotationalCurvature
