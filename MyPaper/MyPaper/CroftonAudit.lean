/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MyPaper.CroftonSampling
import MyPaper.CroftonParametric
import MyPaper.CroftonSurfaceArea
import MyPaper.CroftonAveraging
import MyPaper.External.Crofton

/-! Axiom audit of the complete Crofton proof and its compatibility wrapper.
Every audited Crofton result has only the standard logical axioms. -/
#check MyPaper.Crofton.sliceProbability
#check MyPaper.Crofton.sliceProbability_isProbability
#check MyPaper.Crofton.sliceProbability_ae_bounds
#check MyPaper.Crofton.lintegral_abs_det_eq_lintegral_regularFiberCount
#check MyPaper.Crofton.lintegral_abs_det_eq_lintegral_regularFiberCount_on_open
#check MyPaper.Crofton.measurable_parameterFiberCount
#check MyPaper.Crofton.regular_level_projection_area
#check MyPaper.Crofton.transverseSlice_projection_area
#check MyPaper.Crofton.exists_frame_average_constant
#check MyPaper.Crofton.exists_tangent_average_constant

#print axioms MyPaper.Crofton.matrixMap_norm_le
#print axioms MyPaper.Crofton.ballProbability_isProbability
#print axioms MyPaper.Crofton.ballProbability_ae_mem
#print axioms MyPaper.Crofton.sliceProbability_isProbability
#print axioms MyPaper.Crofton.sliceProbability_ae_bounds
#print axioms MyPaper.Crofton.slice_empty_of_offset_outside
#print axioms MyPaper.Crofton.fiberCount_iUnion
#print axioms MyPaper.Crofton.measurable_fiberCount_iUnion
#print axioms MyPaper.Crofton.regularPoints_measurable
#print axioms MyPaper.Crofton.exists_regular_partition_of_contDiffAt
#print axioms MyPaper.Crofton.measurable_regularFiberCount
#print axioms MyPaper.Crofton.lintegral_restrict_regular
#print axioms MyPaper.Crofton.lintegral_abs_det_eq_lintegral_regularFiberCount
#print axioms MyPaper.Crofton.lintegral_abs_det_eq_lintegral_regularFiberCount_on_open
#print axioms MyPaper.Crofton.regular_augmented_iff
#print axioms MyPaper.Crofton.parameterFiberCount_eq_augmented
#print axioms MyPaper.Crofton.measurable_parameterFiberCount
#print axioms MyPaper.ManifoldGraph.exists_regular_chart
#print axioms MyPaper.Crofton.measurable_regularFiberCount_on_open
#print axioms MyPaper.Crofton.tangentJacobian_eq_frame_abs_det
#print axioms MyPaper.Crofton.normDet_projection_comp
#print axioms MyPaper.Crofton.chart_transverse_iff
#print axioms MyPaper.Crofton.chart_projection_area
#print axioms MyPaper.Crofton.regular_level_projection_area
#print axioms MyPaper.Crofton.transverseSlice_projection_area
#print axioms MyPaper.Crofton.rotateMatrices_preserving
#print axioms MyPaper.Crofton.sliceProbability_rotation_preserving
#print axioms MyPaper.Crofton.exists_frame_rotation
#print axioms MyPaper.Crofton.frameAverage_eq
#print axioms MyPaper.Crofton.exists_positive_frameJacobian
#print axioms MyPaper.Crofton.frameAverage_lt_top
#print axioms MyPaper.Crofton.frameAverage_pos
#print axioms MyPaper.Crofton.slice_frame_average
#print axioms MyPaper.Crofton.exists_frame_average_constant
#print axioms MyPaper.Crofton.exists_tangent_average_constant

#check MyPaper.Crofton.crofton_regular_level_unitBall
#check MyPaper.External.crofton_regular_level_unitBall
#print axioms MyPaper.Crofton.measurable_chart_surface_count
#print axioms MyPaper.Crofton.chart_full_offset_average
#print axioms MyPaper.Crofton.chart_probability_average
#print axioms MyPaper.Crofton.regular_level_probability_average
#print axioms MyPaper.Crofton.crofton_regular_level_unitBall
#print axioms MyPaper.External.crofton_regular_level_unitBall
