/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MyPaper.BezoutReduction
import MyPaper.External.Bezout

/-! Independent audit of the full Bézout proof and the former external
interface, now a proved theorem. The older conditional reductions remain
available but are not used by the full proof. -/
#check MyPaper.Bezout.bezout_nonsingular_real
#check MyPaper.External.bezout_nonsingular_real
#check MyPaper.Bezout.bound_dimension_zero
#check MyPaper.Bezout.bound_dimension_one
#check MyPaper.Bezout.encard_zeroSet_le_finrank
#check MyPaper.Bezout.nonsingular_bound_of_dense_fiber_bound
#check MyPaper.Bezout.GenericCoordinateRingBound
#check MyPaper.Bezout.nonsingular_bound_of_generic_coordinate_ring_bound

#print axioms MyPaper.Bezout.degree_pos_of_surjective
#print axioms MyPaper.Bezout.bound_of_degreeProduct_eq_zero
#print axioms MyPaper.Bezout.bound_dimension_zero
#print axioms MyPaper.Bezout.bound_dimension_one
#print axioms MyPaper.Bezout.evaluation_surjective
#print axioms MyPaper.Bezout.card_le_finrank_quotient
#print axioms MyPaper.Bezout.encard_zeroSet_le_finrank
#print axioms MyPaper.Bezout.exists_local_chart
#print axioms MyPaper.Bezout.exists_isolating_neighborhood
#print axioms MyPaper.Bezout.exists_target_neighborhood
#print axioms MyPaper.Bezout.finite_roots_persist
#print axioms MyPaper.Bezout.nonsingular_bound_of_dense_fiber_bound
#print axioms MyPaper.Bezout.fiber_encard_le_finrank
#print axioms MyPaper.Bezout.nonsingular_bound_of_generic_coordinate_ring_bound
#print axioms MyPaper.Bezout.polynomial_eq_zero_of_eventually
#print axioms MyPaper.Bezout.relation_zero_of_interpolation
#print axioms MyPaper.Bezout.card_simplex_le_weighted
#print axioms MyPaper.Bezout.weighted_dimension_inequality
#print axioms MyPaper.Bezout.bound_of_simplex_growth
#print axioms MyPaper.Bezout.finite_nonsingular_bound
#print axioms MyPaper.Bezout.bezout_nonsingular_real
#print axioms MyPaper.External.bezout_nonsingular_real
