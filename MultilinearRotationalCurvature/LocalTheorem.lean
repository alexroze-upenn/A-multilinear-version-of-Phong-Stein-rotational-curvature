/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalTesting
import MultilinearRotationalCurvature.LocalFinal

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace MultilinearRotationalCurvature

variable {n m : ℕ}

/-- The endpoint assertion of Theorem 1.1 with polynomiality.
Positive dimension is the ambient convention stated in the paper's notation.
The polynomial hypothesis is explicit; it was defined in the statement. -/
theorem localTheorem (hn : 0 < n)
    (π : Fin m → Space n × Space n → ℝ) (x : Space n)
    (y : Fin m → Space n) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k))
    (h : LocalHypotheses π x y q) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : Fin m → Space n × Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (η k)) →
      (∀ k, HasCompactSupport (η k)) →
      (∀ k z, 0 ≤ η k z) →
      (∀ k, Function.support (η k) ⊆ Metric.ball (x, y k) r) →
      LocalEstimate π η x y q := by
  obtain ⟨r, hr, htest⟩ := local_surfaceTestingCondition hn π x y q hpoly h
  refine ⟨r, hr, ?_⟩
  intro η hη hc hpos hsupp
  exact localEstimate_of_surfaceTesting hn π η x y q hpoly h
    (fun k => (hη k).continuous) hpos
    (htest η (fun k => (hη k).continuous) hc hpos hsupp)

end MultilinearRotationalCurvature
