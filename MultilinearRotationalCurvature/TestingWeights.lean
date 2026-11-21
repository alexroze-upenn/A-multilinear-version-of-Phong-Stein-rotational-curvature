/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDerivatives
import Mathlib.Analysis.Normed.Group.Bounded

/-! The cutoff weight in Gressman's surface-measure testing expression. -/
noncomputable section
open scoped ContDiff NNReal
namespace MultilinearRotationalCurvature

def testingWeight {n : ℕ} (π η : Space n × Space n → ℝ) (d : ℕ)
    (z : Space n × Space n) : ℝ :=
  η z ^ (d+1) * ‖fderiv ℝ (fun y => π (z.1,y)) z.2‖ ^ d

theorem testingWeight_nonneg {n : ℕ} (π η : Space n × Space n → ℝ) (d : ℕ)
    (hη : ∀ z, 0 ≤ η z) (z : Space n × Space n) : 0 ≤ testingWeight π η d z :=
  mul_nonneg (pow_nonneg (hη z) _) (pow_nonneg (norm_nonneg _) _)

theorem testingWeight_support_subset {n : ℕ} (π η : Space n × Space n → ℝ) (d : ℕ) :
    Function.support (testingWeight π η d) ⊆ Function.support η := by
  intro z hz
  change η z ≠ 0
  intro hzero
  apply hz
  simp [testingWeight, hzero]

theorem testingWeight_continuous {n : ℕ} {π η : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (hη : Continuous η) (d : ℕ) :
    Continuous (testingWeight π η d) :=
  (hη.pow _).mul (hπ.continuous_y_fderiv.norm.pow _)

theorem testingWeight_compactSupport {n : ℕ} (π η : Space n × Space n → ℝ)
    (d : ℕ) (hη : HasCompactSupport η) : HasCompactSupport (testingWeight π η d) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hη ⊢
  exact hη.mono (fun z hz => by simp [testingWeight, hz])

theorem testingWeight_bound {n : ℕ} {π η : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (hη : Continuous η) (hc : HasCompactSupport η) (d : ℕ) :
    ∃ M : ℝ≥0, ∀ z, testingWeight π η d z ≤ M := by
  obtain ⟨C, hC⟩ := (testingWeight_continuous hπ hη d).bounded_above_of_compact_support
    (testingWeight_compactSupport π η d hc)
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro z
  have hz : |testingWeight π η d z| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC z
  exact (le_abs_self _).trans (hz.trans (le_max_left _ _))

end MultilinearRotationalCurvature
