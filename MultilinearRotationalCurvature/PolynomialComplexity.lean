/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AlgebraicVolume

/-! Coefficient-independent polynomial complexity for the normalized graph.
Only existence of a degree bound is needed for the proposition's constant. -/
noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature

/-- Substituting arbitrary affine-linear polynomials has degree bounded in
terms of the original polynomial, independently of every coefficient. -/
theorem exists_affine_substitution_degree_bound {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    ∃ D : ℕ, ∀ (A : ℕ) (Q : Fin N → MvPolynomial (Fin A) ℝ),
      (∀ i, (Q i).totalDegree ≤ 1) → (P.eval₂ MvPolynomial.C Q).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by intros; simp⟩
  | add P R hP hR =>
    obtain ⟨D, hD⟩ := hP
    obtain ⟨E, hE⟩ := hR
    refine ⟨max D E, ?_⟩
    intro A Q hQ
    rw [MvPolynomial.eval₂_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hD A Q hQ) (hE A Q hQ))
  | mul_X P i hP =>
    obtain ⟨D, hD⟩ := hP
    refine ⟨D+1, ?_⟩
    intro A Q hQ
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hD A Q hQ) (hQ i))

/-- Affine substitution does not increase total degree. This sharper bound
makes the final constant depend on degrees rather than coefficients. -/
theorem totalDegree_affine_substitution_le {N A : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (Q : Fin N → MvPolynomial (Fin A) ℝ) (hQ : ∀ i, (Q i).totalDegree ≤ 1) :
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

def affineDegreeBudget {N : ℕ} (P : MvPolynomial (Fin N) ℝ) : ℕ := P.totalDegree

theorem affineDegreeBudget_spec {N A : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (Q : Fin N → MvPolynomial (Fin A) ℝ) (hQ : ∀ i, (Q i).totalDegree ≤ 1) :
    (P.eval₂ MvPolynomial.C Q).totalDegree ≤ affineDegreeBudget P :=
  totalDegree_affine_substitution_le P Q hQ

/-- The volume estimate with the codimension supplied by an equality. -/
theorem algebraic_volume_bound_codim (N q m : ℕ) (hdim : q+m=N) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Fin q → MvPolynomial (Fin N) ℝ,
      MeasureTheory.Measure.euclideanHausdorffMeasure m
        (regularZeroSet (polynomialSystem P) ∩ Metric.ball 0 1) ≤
          ENNReal.ofReal (C * (degreeProduct P : ℝ)) := by
  have hq : q = N-m := by omega
  subst q
  exact algebraic_volume_bound N m (by omega)

end MultilinearRotationalCurvature
