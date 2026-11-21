/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.External.Gressman

/-! The final application of the external testing criterion. The local
geometric argument must supply `surfaceTestingCondition`; it is not assumed
by `localTheorem`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace MultilinearRotationalCurvature

theorem localEstimate_of_surfaceTesting {n m : ℕ} (hn : 0 < n)
    (π η : Fin m → Space n × Space n → ℝ) (x : Space n)
    (y : Fin m → Space n) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k)) (h : LocalHypotheses π x y q)
    (hη : ∀ k, Continuous (η k)) (hηpos : ∀ k z, 0 ≤ η k z)
    (htest : surfaceTestingCondition π η (fun k => curvatureDimension (π k) x (y k)) q) :
    LocalEstimate π η x y q := by
  have hm : 0 < m := by
    by_contra hm
    have he : m = 0 := by omega
    subst m
    have hs := h.2.2.1
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  exact External.gressman_sufficiency hn hm π η _ q hpoly hη hηpos
    (fun k => regular_curvatureDimension_pos (π k) x (y k) (h.1 k)) h.2.1 h.2.2.1 htest

end MultilinearRotationalCurvature
