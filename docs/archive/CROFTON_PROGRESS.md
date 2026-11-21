# Crofton: all six steps proved

The full `External.crofton_regular_level_unitBall` declaration is now a theorem
wrapper. The proof uses only Lean's standard logical axioms. See
`CROFTON_PROOF.md` for the final assembly and verification.

## 1. The averaging probability measure

`MultilinearRotationalCurvature/CroftonSampling.lean` constructs `sliceProbability N m` on the exact
existing parameter type `(Space N →L[ℝ] Space m) × Space m`.

Matrix coordinates are `EuclideanSpace ℝ (Fin m × Fin N)`. Their Euclidean
norm is the Frobenius norm. The continuous linear map `matrixMap` turns these
coordinates into the corresponding linear operator. Its operator norm is
proved at most the coordinate norm, by finite-sum Cauchy–Schwarz.

`ballProbability` is Lebesgue measure restricted to the open unit ball and
scaled by the reciprocal of that ball's volume. Positivity and finiteness
prove it is a probability measure. This includes zero-dimensional spaces.
`sliceProbability` is the pushforward of the product of the matrix and offset
ball probabilities under `(A,t) ↦ (matrixMap A,t)`.

Proved properties include:

- `sliceProbability_isProbability`: total mass is one.
- `sliceProbability_ae_bounds`: almost every parameter satisfies
  `norm L < 1` and `norm t < 1`.
- `slice_empty_of_offset_outside`: an operator with norm at most one has no
  slice intersections inside the ambient open unit ball at offsets with
  norm at least one.

Orthogonal invariance and the averaged tangent determinant are proved in step 4.

## 2. Equal-dimensional regular-fiber counting

`regularFiberCount f s y` counts points x in s with f(x)=y and det(Df_x) nonzero,
using extended cardinality converted to `ENNReal`.

`MultilinearRotationalCurvature.Crofton.lintegral_abs_det_eq_lintegral_regularFiberCount` proves

    integral_s ofReal(abs(det Df_x)) dμ
      = integral_y regularFiberCount f s y dμ,

for a C¹ map f:E→E on a finite-dimensional real normed space, a Borel set s,
and any additive Haar measure μ on E. This specializes to Euclidean Lebesgue
measure. There are no injectivity, finite-fiber, boundedness, finite-integral,
or positive-dimension assumptions.

An additional `_on_open` theorem assumes only `ContDiffOn ℝ 1 f U`, with U open
and s a Borel subset of U. This version is suitable for implicit-function
charts. Its proof uses a measurable piecewise extension and local derivative
agreement; it does not assume a globally C¹ extension of the chart.

The proof is split into:

- `CroftonCounting.lean`: counting on a countable disjoint Borel partition
  into injective pieces. The fiber count is a sum of indicators of the piece
  images; measurable images give measurable counts, including infinite values.
- `CroftonRegularCharts.lean`: inverse-function charts and countable disjoint
  Borel partitions of the regular locus. A stronger version requires C¹
  regularity only at points in the integration domain.
- `CroftonRegularArea.lean`: apply Mathlib's injective Jacobian formula on
  each piece, sum using nonnegative integrals, and delete the critical part
  because its determinant is zero. No Sard theorem is assumed.

## Joint parameter measurability

`CroftonParametric.lean` proves `measurable_parameterFiberCount` for any jointly
C¹ family F:A×X→X, where A and X are finite-dimensional real normed spaces,
and any Borel source set S⊆A×X. The counted set at (a,y) is

    {x | (a,x)∈S, det D_x(F(a,·)) ≠ 0, F(a,x)=y}.

Measurability is joint in (a,y), not just separate for each fixed a.
The proof applies the preceding regular-fiber decomposition to the augmented
map `(a,x) ↦ (a,F(a,x))`. It proves explicitly that nonsingularity of the
augmented derivative is equivalent to nonsingularity of the derivative in x.
A fiber bijection identifies the two extended cardinalities.

## 3. Transfer to the regular level manifold

`MultilinearRotationalCurvature/CroftonSurfaceArea.lean` proves
`MultilinearRotationalCurvature.Crofton.transverseSlice_projection_area` with the exact dimensions
and transverse-slice predicate of the current external interface. For every
C¹ map F:R^N→R^(N-m), m≤N, and every linear map L:R^N→R^m, it proves that
the transverse count is Borel measurable in the offset and

    integral_t #(transverseSlice F (L,t)) dt
      = integral_(regularZeroSet F intersect unitBall) J_T(L,x) dH^m(x).

Here `J_T(L,x)` is `tangentJacobian F L x`, defined intrinsically as the norm
determinant of L restricted to ker DF_x. The proof also establishes that it
equals `abs(det(L composed with E))` for every orthonormal tangent frame E.
The more general `regular_level_projection_area` theorem works on any Borel
subset of the regular level set. Counts and either integral may be infinite;
no polynomiality, finite-area, positive-dimension, or rank assumption on L
is added.

The new modules are:

- `CroftonTangent.lean`: tangent Jacobian factorization; surjectivity of the
  combined differential (DF,L) iff DF is surjective and L is surjective on
  ker DF; and equivalence between chart-projection nonsingularity and the
  exact derivative condition in `transverseSlice`.
- `CroftonSurfaceChart.lean`: weighted Hausdorff area on an injective chart,
  followed by the step-2 open-domain counting formula. A fiber bijection
  transfers the chart count to the ambient manifold points.
- `CroftonSurfaceArea.lean`: a countable disjoint Borel partition subordinate
  to the regular-level charts. Both the nonnegative integrals and extended
  fiber counts add over this partition. This proves the global formula and
  measurability in the offset.

The internal `RegularChart` structure now records injectivity of its derivative.
This property is proved in the existing implicit-function construction by
differentiating its C¹ coordinate left inverse. It is not inferred from
injectivity of the chart map alone, which would be invalid, and it adds no
hypothesis to the final projection formula or existing paper theorems.

`CroftonRegularArea.lean` also now exports Borel measurability of regular-fiber
counts on open C¹ domains. This avoids assuming global smoothness of the
implicit-function parametrizations.

## 4. Orthogonal invariance and the averaged tangent determinant

`MultilinearRotationalCurvature/CroftonAveraging.lean` proves
`MultilinearRotationalCurvature.Crofton.exists_tangent_average_constant`: for fixed N and m there is
a finite real number kappa>0 such that, at every regular point of every level
set with q+m=N,

    integral_A ofReal(J_T(matrixMap A,x)) d(matrix-ball probability)
      = ofReal kappa

and the same equality holds when integrating over the full affine-slice
probability `sliceProbability N m`. The constant is chosen before the map F,
the point x, or the tangent plane. Zero-dimensional cases are included.

The proof is split into four modules:

- `CroftonOrthogonal.lean` constructs the matrix-coordinate action of right
  composition by an ambient orthogonal transformation. Each row is transformed
  by the inverse orthogonal map. The action preserves the Frobenius norm,
  Lebesgue measure, and hence normalized unit-ball measure. It also proves
  invariance of the full slice probability, leaving the offset unchanged.
- `CroftonFrameAverage.lean` extends an isometry between the ranges of two
  orthonormal frames to an ambient orthogonal transformation. Changing
  variables by the matrix action proves that their determinant averages agree.
- `CroftonAverageBounds.lean` proves the common average is finite by continuity
  on the compact closed matrix ball and concentration of the sampling measure
  on the open ball. For positivity, it constructs a sufficiently small scalar
  multiple of the adjoint frame. This lies strictly inside the sampling ball
  and composes with the frame to a positive scalar times the identity. The
  determinant is positive there, and continuity gives a nonempty open set of
  positive Lebesgue measure on which it remains positive.
- `CroftonAveraging.lean` packages the average as `ofReal kappa` for a positive
  finite real kappa. It identifies this frame average with the intrinsic tangent
  Jacobian average, using an orthonormal basis of ker DF_x. Integrating out the
  independent probability distribution on offsets leaves the average unchanged.

No Crofton theorem, generic area bound, polynomiality assumption, or finite-area
hypothesis is used in these proofs. Steps 5–6 integrate the step-3 identity over projections, match the offset-volume
normalization, and replace the original Crofton axiom.

## 5–6. Integration, normalization, and axiom removal

`CroftonChartMeasurable.lean` applies the regular-fiber counting result to
jointly C¹ families on open chart domains, proving joint measurability of
the actual ambient transverse counts. `CroftonChartTonelli.lean` applies
Tonelli to the matrix coordinates and Euclidean chart coordinates. This
avoids any sigma-finiteness requirement on ambient lower-dimensional
Hausdorff measure. Its integrands are nonnegative and may have infinite
integrals.

`CroftonNormalization.lean` restricts the offset integral to the unit ball
using the contraction support already proved in step 1, then divides by
its finite positive volume. `CroftonFull.lean` sums over a countable disjoint
Borel chart partition, and inverts the resulting positive finite scalar.
The resulting theorem has exactly the original external interface.
`External/Crofton.lean` now wraps this proof and declares no axiom.

Pure tangent definitions and chart calculus were separated into
`RegularLevelDefs.lean` and `RegularChartCalculus.lean` to remove a former
import path through the algebraic-volume bound. The public definitions and
lemma statements are unchanged; this makes the Crofton proof independent
of its downstream algebraic applications.

The final proof, its intermediate results, and compatibility wrapper are
checked in `MultilinearRotationalCurvature/CroftonAudit.lean`. All audited Crofton results use only
`[propext, Classical.choice, Quot.sound]`, with no `sorry` or new mathematical
axiom. The only remaining mathematical axiom in the paper's final theorem
is the explicit Gressman interface.

Verification uses the pinned Lean 4.36.0-rc1 compiler with
`autoImplicit=false` and `maxSynthPendingDepth=3`. Unchanged compiled dependency
artifacts are copied to `/tmp/CroftonLeanCache` and loaded through
`/tmp/run-crofton.py` to avoid slow mounted-file reads. This records direct
compiler checking, not a fresh standard `lake build`.
