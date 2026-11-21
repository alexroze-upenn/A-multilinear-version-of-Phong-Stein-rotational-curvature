/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.ManifoldGraphArea

/-!
# Proved graph area on a regular C¹ level set (compatibility interface)

This declaration formerly assumed a manifold specialization of the area
formula. It is now a theorem, proved from the Euclidean area formula,
implicit-function charts, and countable measure additivity.
The original hypotheses and conclusion are preserved, including the factor
2^m from scaling the graph by 1/2. No finite-area, global Lipschitz, or
additional rank hypothesis is introduced.

The proof uses no external mathematical assumption. See
`MANIFOLD_AREA_PROOF.md` and `MultilinearRotationalCurvature/ManifoldAreaAudit.lean`.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature.External
theorem regular_level_graph_area {N q m n : ℕ} (hdim : q+m=N)
    (P : Space N → Space q) (hP : ContDiff ℝ 1 P)
    (G : Space N → Space n) (U : Set (Space N)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) :
    (∫⁻ x in regularZeroSet P ∩ Metric.ball 0 1 ∩ U,
      ENNReal.ofReal (graphTangentJacobian P G x) ∂Measure.euclideanHausdorffMeasure m) =
      ENNReal.ofReal ((2:ℝ)^m) * Measure.euclideanHausdorffMeasure m
        (scaledGraph G '' (regularZeroSet P ∩ Metric.ball 0 1 ∩ U)) := by
  exact ManifoldGraph.regular_level_graph_area hdim P hP G U hU hG
end MultilinearRotationalCurvature.External
