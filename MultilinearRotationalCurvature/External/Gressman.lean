/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDefinitions
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# External sufficiency criterion for polynomial Radon transforms

Philip T. Gressman, *Testing conditions for multilinear Radon--Brascamp--Lieb
inequalities*, arXiv:2201.12201v1 (28 January 2022), Theorem 1,
equations (1)--(6), especially the sufficiency assertion following (6):
https://arxiv.org/html/2201.12201v1#S1.Thmtheorem1

This is the hypersurface specialization k_j=1, n_j=n, and p_j=(d_j+1)/d_j>1.
The paper's weight is w=η ‖d_yπ‖. Since dσ=dH/‖d_yπ‖, its testing density
is η^(d+1) ‖d_yπ‖^d / ‖W ∇_xπ‖^d, exactly as below. Polynomiality in all
(x,y) coordinates implies the source's uniformly bounded polynomial degree
in x. The testing theorem is adopted as an explicit hypothesis.
This interface includes its customary signed-Lp formulation: absolute values
reduce signed inputs to nonnegative ones, and the Lp estimate extends from
Borel representatives. Those measure-theoretic extensions are part of this
external testing hypothesis; no curvature or local-testing fact is assumed. Scaling Hausdorff measure by a fixed positive dimensional
constant changes neither finiteness of the testing quantity nor existence of
the operator bound. The testing integrals below use normalized Euclidean
Hausdorff measure, consistently with the geometric bounds; the output operator
keeps the existing unnormalized measure. This fixed dimensional normalization
is included in the stated external criterion.

No rotational-curvature, BL, local-frame, or local-testing assertion from the
user's manuscript is included in this external assumption. All of those must
be proved before this criterion can be applied.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace MultilinearRotationalCurvature

def normalizedFiberMeasure {n : ℕ} (π : Space n × Space n → ℝ) (x : Space n) :
    Measure (Space n) :=
  (Measure.euclideanHausdorffMeasure (n-1)).restrict (regularFiber π x)

def surfaceTestingCondition {n m : ℕ} (π η : Fin m → Space n × Space n → ℝ)
    (d : Fin m → ℕ) (q : Fin m → ℝ) : Prop :=
  ∃ A : ℝ≥0, ∀ (x : Space n) (W : Space n ≃L[ℝ] Space n),
    |W.toLinearEquiv.toLinearMap.det| = 1 →
    (∏ k, (∫⁻ y, ENNReal.ofReal
      ((η k (x,y)) ^ (d k + 1) *
        ‖fderiv ℝ (fun z => π k (x,z)) y‖ ^ d k /
        ‖W (xNormal (π k) x y)‖ ^ d k) ∂normalizedFiberMeasure (π k) x) ^
      (q k / ((d k : ℝ) + 1))) ≤ A

namespace External
/-- Gressman's sufficiency criterion in the signed-Lp hypersurface
form explicitly adopted as an external hypothesis above. Its geometric testing condition remains a hypothesis. -/
axiom gressman_sufficiency {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π η : Fin m → Space n × Space n → ℝ) (d : Fin m → ℕ) (q : Fin m → ℝ)
    (hpoly : ∀ k, IsPolynomial (π k)) (hη : ∀ k, Continuous (η k))
    (hηpos : ∀ k z, 0 ≤ η k z) (hd : ∀ k, 0 < d k) (hq : ∀ k, 0 < q k)
    (hscale : ∑ k, q k * (d k : ℝ) / ((d k : ℝ) + 1) = n)
    (htest : surfaceTestingCondition π η d q) :
    ∃ C : ℝ≥0, ∀ f : Fin m → Space n → ℝ,
      (∀ k, MemLp (f k) (inputExponent (d k)) volume) →
      (∫⁻ x, ∏ k, (ENNReal.ofReal |radonTransform (π k) (η k) (f k) x|) ^ q k) ≤
        C * ∏ k, (eLpNorm (f k) (inputExponent (d k)) volume) ^ q k

end External
end MultilinearRotationalCurvature
