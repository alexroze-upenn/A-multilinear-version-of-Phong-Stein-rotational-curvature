/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.MvPolynomial.Eval
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Definitions and elementary facts for Theorem 1.1

Polynomiality of `π` is an explicit hypothesis.
It is expressed by evaluation of a multivariate polynomial in 2n coordinates.
Every declaration in this module is proved without external axioms.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ContDiff
attribute [local instance] Classical.propDecidable
namespace MultilinearRotationalCurvature

variable {n m : ℕ}

/-- A polynomial in all x and y coordinates, with no degree restriction. -/
def IsPolynomial (π : Space n × Space n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n ⊕ Fin n) ℝ,
    ∀ x y, π (x, y) = MvPolynomial.eval (Sum.elim (fun i => x i) (fun i => y i)) P

/-- Polynomiality supplies all the smoothness required in the local argument. -/
theorem IsPolynomial.contDiff {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) : ContDiff ℝ ∞ π := by
  obtain ⟨P, hP⟩ := hπ
  have hcoord : ∀ i : Fin n ⊕ Fin n,
      ContDiff ℝ ∞ (fun z : Space n × Space n =>
        Sum.elim (fun i => z.1 i) (fun i => z.2 i) i) := by
    intro i
    cases i with
    | inl i => exact (contDiff_piLp_apply 2).comp contDiff_fst
    | inr i => exact (contDiff_piLp_apply 2).comp contDiff_snd
  have heval : ContDiff ℝ ∞ (fun z : Space n × Space n =>
      MvPolynomial.eval (Sum.elim (fun i => z.1 i) (fun i => z.2 i)) P) := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n × Space n => a))
    | add P Q hP hQ => simpa only [MvPolynomial.eval_add] using hP.add hQ
    | mul_X P i hP =>
        simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hP.mul (hcoord i)
  have heq : π = fun z =>
      MvPolynomial.eval (Sum.elim (fun i => z.1 i) (fun i => z.2 i)) P :=
    funext fun z => hP z.1 z.2
  rw [heq]
  exact heval

/-- The x-normal appearing in the lower left column of A. -/
def xNormal (π : Space n × Space n → ℝ) (x y : Space n) : Space n :=
  gradient (fun z => π (z, y)) x

def yDifferential (π : Space n × Space n → ℝ) (x y : Space n) :
    Space n →ₗ[ℝ] ℝ :=
  (fderiv ℝ (fun z => π (x, z)) y).toLinearMap

/-- The mixed block, with x indexing its rows and y its columns. -/
def mixedDifferential (π : Space n × Space n → ℝ) (x y : Space n) :
    Space n →ₗ[ℝ] Space n :=
  (fderiv ℝ (fun z => xNormal π x z) y).toLinearMap

def regularFiber (π : Space n × Space n → ℝ) (x : Space n) : Set (Space n) :=
  {y | π (x, y) = 0 ∧ yDifferential π x y ≠ 0 ∧ xNormal π x y ≠ 0}

def localCurvatureSpace (π : Space n × Space n → ℝ) (x y : Space n) :
    Submodule ℝ (Space n) :=
  curvatureSpace (yDifferential π x y) (xNormal π x y) (mixedDifferential π x y)

def curvatureDimension (π : Space n × Space n → ℝ) (x y : Space n) : ℕ :=
  Module.finrank ℝ (localCurvatureSpace π x y)

/-- Surface measure, restricted to the regular zero fiber. -/
def fiberMeasure (π : Space n × Space n → ℝ) (x : Space n) : Measure (Space n) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict (regularFiber π x)

/-- The surface integral in the paper, for real-valued inputs. -/
def radonTransform (π η : Space n × Space n → ℝ) (f : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∫ y, f y * η (x, y) ∂fiberMeasure π x

def inputExponent (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) / d)

/-- The input exponent is strictly above one because the curvature dimension is positive. -/
theorem one_lt_inputExponent_real (d : ℕ) (hd : 0 < d) :
    1 < ((d : ℝ) + 1) / d := by
  apply (lt_div_iff₀ (Nat.cast_pos.mpr hd)).2
  simpa only [one_mul] using lt_add_one (d : ℝ)

/-- Its Hölder conjugate is exactly d+1, as used in the testing criterion. -/
theorem inputExponent_reciprocal_sum (d : ℕ) :
    1 / (((d : ℝ) + 1) / d) + 1 / ((d : ℝ) + 1) = 1 := by
  rw [one_div_div, ← add_div]
  exact div_self (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) zero_lt_one))

/-- The manuscript's scaling is the testing theorem's hypersurface scaling. -/
theorem testing_scaling_summand (d : ℕ) (q : ℝ) :
    q / (((d : ℝ) + 1) / d) = q * d / ((d : ℝ) + 1) := by
  rw [div_div_eq_mul_div]

/-- Exact scaling and subspace hypotheses in the first theorem. -/
def LocalHypotheses (π : Fin m → Space n × Space n → ℝ)
    (x : Space n) (y : Fin m → Space n) (q : Fin m → ℝ) : Prop :=
  (∀ k, y k ∈ regularFiber (π k) x) ∧
  (∀ k, 0 < q k) ∧
  (∑ k, q k * (curvatureDimension (π k) x (y k) : ℝ) /
    ((curvatureDimension (π k) x (y k) : ℝ) + 1)) = n ∧
  ∀ V : Submodule ℝ (Space n),
    (∑ k, if xNormal (π k) x (y k) ∈ V then
      q k / ((curvatureDimension (π k) x (y k) : ℝ) + 1) *
        (Module.finrank ℝ ↥(localCurvatureSpace (π k) x (y k) ⊓ V) : ℝ)
      else 0) ≤ (Module.finrank ℝ V : ℝ)

theorem regular_curvatureDimension_pos (π : Space n × Space n → ℝ)
    (x y : Space n) (hy : y ∈ regularFiber π x) :
    0 < curvatureDimension π x y := by
  exact curvatureSpace_finrank_pos _ _ _ hy.2.2

/-- The implicit constant is finite and independent of the input functions.
The cutoff is fixed before choosing the constant. -/
def LocalEstimate (π η : Fin m → Space n × Space n → ℝ) (x : Space n)
    (y : Fin m → Space n) (q : Fin m → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : Fin m → Space n → ℝ,
    (∀ k, MemLp (f k) (inputExponent (curvatureDimension (π k) x (y k))) volume) →
    (∫⁻ z, ∏ k, (ENNReal.ofReal |radonTransform (π k) (η k) (f k) z|) ^ (q k)) ≤
      (C : ℝ≥0∞) * ∏ k,
        (eLpNorm (f k) (inputExponent (curvatureDimension (π k) x (y k))) volume) ^
          (q k)

end MultilinearRotationalCurvature
