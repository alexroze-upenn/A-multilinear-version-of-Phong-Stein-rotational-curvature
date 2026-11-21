/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaAssembly

/-!
# Proved Euclidean area formula (compatibility interface)

This declaration formerly assumed the injective area formula as an external
axiom. It is now a theorem proved by `MultilinearRotationalCurvature.AreaFormula.euclidean_area_formula`.
The original interface is preserved for existing applications. The new proof
requires neither global Lipschitzness nor r ≤ n, so those original hypotheses
remain accepted here but are not used.

The mathematical reference is Cibotaru–de Lira, arXiv:1305.2968v2,
Theorem 4.1(a). No part of that reference is assumed by this Lean proof.
See `AREA_FORMULA_PROOF.md` for the construction and `AreaFormulaAudit.lean`
for the dependencies: only propext, Classical.choice, and Quot.sound.
-/
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace MultilinearRotationalCurvature.External

/-- Injective, everywhere-differentiable specialization of the published area formula. -/
theorem euclidean_area_formula {r n : ℕ} (hrn : r ≤ n)
    (f : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (hLip : ∃ K : ℝ≥0, LipschitzWith K f) (hDiff : Differentiable ℝ f)
    (s : Set (EuclideanSpace ℝ (Fin r))) (hs : MeasurableSet s)
    (hInj : Set.InjOn f s) :
    Measure.euclideanHausdorffMeasure r (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  exact MultilinearRotationalCurvature.AreaFormula.euclidean_area_formula f hDiff s hs hInj

end MultilinearRotationalCurvature.External
