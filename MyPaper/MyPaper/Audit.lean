/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MyPaper

#print axioms MyPaper.ennreal_prod_iSup
#print axioms MyPaper.prod_lintegral_le_of_pointwise_product
#print axioms MyPaper.integralBound_jacobian
#print axioms MyPaper.geometricBound_lintegral
#print axioms MyPaper.integralBound_kernel_factorization
#print axioms MyPaper.integralBound_inverse_product
#print axioms MyPaper.prod_integral_le_of_lintegral_bound
#print axioms MyPaper.integralBoundLemma_lintegral
#print axioms MyPaper.integralBoundLemma

#print axioms MyPaper.mem_curvatureSpace_iff
#print axioms MyPaper.normal_mem_curvatureSpace
#print axioms MyPaper.curvatureSpace_finrank_pos
#print axioms MyPaper.regular_curvatureDimension_pos
#print axioms MyPaper.IsPolynomial.contDiff
#print axioms MyPaper.one_lt_inputExponent_real
#print axioms MyPaper.inputExponent_reciprocal_sum
#print axioms MyPaper.testing_scaling_summand
#print axioms MyPaper.localTheorem

#print axioms MyPaper.wiggleRoomProposition
#print axioms MyPaper.projection_wiggle

#print axioms MyPaper.wiggleRoomProposition_linear
#print axioms MyPaper.discreteBLBound
#print axioms MyPaper.angularMap_injective
#print axioms MyPaper.blQ_pos
#print axioms MyPaper.angularMap_contDiff
#print axioms MyPaper.inverse_power_layercake
#print axioms MyPaper.flag_tail_integral
#print axioms MyPaper.flag_tail_bound

-- Independent-row sublevel bounds use only Lean/Mathlib's standard axioms.
#print axioms MyPaper.volume_coordinate_box
#print axioms MyPaper.volume_affine_coordinate_bound
#print axioms MyPaper.anisotropic_affine_sublevel
#print axioms MyPaper.anisotropic_affine_sublevel_normalized
#print axioms MyPaper.anisotropic_affine_sublevel_exists_constant
#print axioms MyPaper.exists_prefix_basis
#print axioms MyPaper.coordinateRows_span_top
#print axioms MyPaper.exists_flag_row_coordinates
#print axioms MyPaper.anisotropic_affine_sublevel_of_injective

-- Layer cake, flag-rank rewriting, and the resulting affine integral bound.
#print axioms MyPaper.inverse_power_log_layercake
#print axioms MyPaper.inverse_power_log_layercake_truncated
#print axioms MyPaper.finite_flag_tail_bound
#print axioms MyPaper.pivot_product_on_flag_interval
#print axioms MyPaper.layercake_pivot_bound_shifted
#print axioms MyPaper.pivotWeight_eq_flagWeight
#print axioms MyPaper.layercake_pivot_integral_bound
#print axioms MyPaper.affine_layercake_bound

-- Singular coordinates and determinant normalization.
#print axioms MyPaper.exists_singular_norm_coordinates
#print axioms MyPaper.exists_normalized_singular_coordinates
#print axioms MyPaper.normalized_affine_kernel
#print axioms MyPaper.determinant_one_singular_coordinates
#print axioms MyPaper.orthogonal_kernel_invariant

-- Admissibility, coordinate flags, and separation cutoffs in every frame.
#print axioms MyPaper.rowRank_add_intersection
#print axioms MyPaper.finrank_trailingFlag
#print axioms MyPaper.closed_near_implies_open_near
#print axioms MyPaper.exists_admissible_cutoff
#print axioms MyPaper.admissible_cutoff_separation
#print axioms MyPaper.admissible_nearFlag_dimension
#print axioms MyPaper.admissible_rotate
#print axioms MyPaper.admissible_orthogonal_cutoffs

-- Local uniformity with the center's pivots and cutoffs fixed.
#print axioms MyPaper.local_uniform_sublevel
#print axioms MyPaper.local_uniform_separation
#print axioms MyPaper.local_uniform_admissible_data
#print axioms MyPaper.local_uniform_layercake

-- Endpoint exponents and the discrete normalized product bound.
#print axioms MyPaper.rankEndpoint_eq_gap_exponent
#print axioms MyPaper.flag_sums_product_le
#print axioms MyPaper.local_normalized_kernel_product

-- Compact parameter sets and all orthogonal frames.
#print axioms MyPaper.compact_uniform_bound
#print axioms MyPaper.isCompact_orthogonalOperators
#print axioms MyPaper.compact_normalized_kernel_product

-- General determinant scale and the complete corrected BL inequality.
#print axioms MyPaper.compact_weighted_kernel_bound
#print axioms MyPaper.blInequalityLemma

-- The Jacobian and regularity proofs use only Lean/Mathlib's standard axioms.
#print axioms MyPaper.angularMap_jacobian
#print axioms MyPaper.angularMap_lipschitz
#print axioms MyPaper.surfaceKernel_integrableOn_ball
-- These additionally use precisely the external, cited general area formula.
#print axioms MyPaper.surface_area_image
#print axioms MyPaper.surface_area_identity
#print axioms MyPaper.surface_area_identity_closedBall
#print axioms MyPaper.blOmega_ne_top
#print axioms MyPaper.blOmega_toReal_pos

-- The algebraic-volume lemma uses precisely the cited Crofton and Bézout interfaces.
#print axioms MyPaper.regularZeroSet_eq_rank
#print axioms MyPaper.polynomialSystem_contDiff
#print axioms MyPaper.sliceEquation_degree_le_one
#print axioms MyPaper.transverseSlice_encard_le
#print axioms MyPaper.algebraic_volume_bound
#print axioms MyPaper.algebraic_volume_finite
#print axioms MyPaper.algebraic_volume_bound_real

-- Claim inside geometricBound: only the existing general area formula is external.
#print axioms MyPaper.radial_halfspace_image_subset
#print axioms MyPaper.singularBox_half_volume
#print axioms MyPaper.singularBox_norm_bounds
#print axioms MyPaper.geometric_lower_claim
#print axioms MyPaper.geometricBound_lower_claim

-- Proposition geometricBound: all external dependencies remain explicit.
#print axioms MyPaper.jacobian_quotient_bound
#print axioms MyPaper.graphPatchMap_surjective
#print axioms MyPaper.graphPatch_degree_bound
#print axioms MyPaper.scaledNormalizedGraph_regular_patch
#print axioms MyPaper.normalized_graph_area_bound
#print axioms MyPaper.graphLinear_normDet
#print axioms MyPaper.restricted_singular_product_le_graph
#print axioms MyPaper.geometricJacobian_zero_of_area_zero
#print axioms MyPaper.geometricBound

#print axioms MyPaper.blOmega_ne_top_of_injective
#print axioms MyPaper.geometricOmega_ne_top

-- Completed endpoint theorem: one explicit external interface, no sorryAx.
#print axioms MyPaper.local_surfaceTestingCondition
#print axioms MyPaper.localEstimate_of_surfaceTesting
#print axioms MyPaper.localTheorem

-- The former area-formula axiom is now proved from Mathlib.
#print axioms MyPaper.AreaFormula.euclidean_area_formula
#print axioms MyPaper.External.euclidean_area_formula

-- The former singular-value interlacing axiom is now proved from Mathlib.
#print axioms MyPaper.singularValues_isometric_restriction_le
#print axioms MyPaper.External.singularValues_isometric_restriction_le

-- The former regular-level graph-area axiom is now proved from Mathlib.
#print axioms MyPaper.ManifoldGraph.regular_level_graph_area
#print axioms MyPaper.External.regular_level_graph_area

-- The former nonsingular real Bézout axiom is now proved from Mathlib.
#print axioms MyPaper.Bezout.bezout_nonsingular_real
#print axioms MyPaper.External.bezout_nonsingular_real

-- Crofton and its projection-area components are proved without external axioms.
#print axioms MyPaper.Crofton.regular_level_projection_area
#print axioms MyPaper.Crofton.transverseSlice_projection_area

-- Crofton step 4: invariant finite positive tangent averages.
#print axioms MyPaper.Crofton.sliceProbability_rotation_preserving
#print axioms MyPaper.Crofton.exists_tangent_average_constant

-- Crofton is now proved; only the authorized Gressman interface remains.
#print axioms MyPaper.Crofton.crofton_regular_level_unitBall
#print axioms MyPaper.External.crofton_regular_level_unitBall
