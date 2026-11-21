/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonFull

/-!
# Crofton for regular C¹ level sets (proved compatibility interface)

Jan Rataj, *Three lectures on geometric measure theory*, Sandbjerg, 2007,
§1.6, Theorem 1.14 and the Crofton formula on p. 6 (following Example 1.1).
https://www.karlin.mff.cuni.cz/~rataj/GMT_Sandbjerg_2007.pdf

The former external assumption is now a proved theorem. The construction uses
uniform Frobenius-ball matrices and uniform offsets, rather than assuming a
Grassmannian Crofton identity. Regular-level charts, the injective area formula,
transverse fiber counting, orthogonal invariance, and Tonelli establish the
original probability-normalized identity, including possibly infinite area.
All hypotheses and the conclusion of the original interface are unchanged.
The citation above records the original mathematical provenance; no result
from that source is assumed by this proof.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature.External

theorem crofton_regular_level_unitBall (N m : ℕ) (hm : m ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∃ μ : Measure (CroftonParameters N m),
      μ Set.univ = 1 ∧
      ∀ (F : Space N → Space (N-m)), ContDiff ℝ 1 F →
        Measure.euclideanHausdorffMeasure m (regularZeroSet F ∩ Metric.ball 0 1) =
          ENNReal.ofReal C * ∫⁻ s, (transverseSlice F s).encard.toENNReal ∂μ :=
  MultilinearRotationalCurvature.Crofton.crofton_regular_level_unitBall N m hm

end MultilinearRotationalCurvature.External
