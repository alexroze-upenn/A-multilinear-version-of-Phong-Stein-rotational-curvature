/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Data.Set.Card

/-! Definitions shared by the algebraic-volume, Crofton, and Bézout proofs. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature

/-- Evaluation of a finite system of real polynomials, with Euclidean target. -/
def polynomialSystem {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) (x : Space N) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x j) (P i))

/-- The author's convention: product of the total degrees, empty product one. -/
def degreeProduct {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) : ℕ := ∏ i, (P i).totalDegree

/-- The regular zero set; surjectivity is equivalent to full target rank. -/
def regularZeroSet {N q : ℕ} (F : Space N → Space q) : Set (Space N) :=
  {x | F x = 0 ∧ Function.Surjective (fderiv ℝ F x)}

/-- An affine slice is specified by equations Lx = t. -/
abbrev CroftonParameters (N m : ℕ) := (Space N →L[ℝ] Space m) × Space m

instance croftonParametersMeasurableSpace (N m : ℕ) :
    MeasurableSpace (CroftonParameters N m) := borel _

/-- Combine the defining equations and the equations of the affine slice. -/
def slicedSystem {N q m : ℕ} (F : Space N → Space q)
    (s : CroftonParameters N m) (x : Space N) : EuclideanSpace ℝ (Fin q ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim (fun i => F x i) (fun j => (s.1 x - s.2) j))

/-- Count transverse intersections only. Tangencies contribute zero to Crofton
by the area/coarea formula, and transverse zeros are controlled by Bézout. -/
def transverseSlice {N q m : ℕ} (F : Space N → Space q)
    (s : CroftonParameters N m) : Set (Space N) :=
  {x | x ∈ Metric.ball 0 1 ∧ F x = 0 ∧ s.1 x = s.2 ∧
    Function.Surjective (fderiv ℝ (slicedSystem F s) x)}

end MultilinearRotationalCurvature
