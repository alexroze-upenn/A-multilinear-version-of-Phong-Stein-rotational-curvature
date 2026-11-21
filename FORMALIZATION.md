# Formalization status

The first theorem of Alex Rose, *A multilinear version of Phong–Stein
rotational curvature* is proved in Lean as
`MultilinearRotationalCurvature.localTheorem`, with the polynomiality hypothesis.
There are no remaining `sorry` terms in the project proofs. The theorem is
proved relative to the single explicitly stated external interface below.

The Lake project is at the repository root. It uses Lean
4.36.0-rc1 and Mathlib pinned to the matching release and commit.

## Statement and proof

`MultilinearRotationalCurvature/LocalDefinitions.lean` defines polynomiality, the curvature spaces,
regular zero fibers, surface measure, Radon transforms, exponents, numerical
hypotheses, and the endpoint estimate. `MultilinearRotationalCurvature/LocalTheorem.lean` proves the
original formal statement without adding hypotheses or weakening its conclusion.
It uses real-valued Lp inputs and smooth, compactly supported nonnegative cutoffs.
The positive support radius is chosen before the cutoffs; the finite estimate
constant may depend on them. Positive ambient dimension is the convention in
the manuscript's notation section.

The proof follows the manuscript's polynomial argument:

1. `LocalFrames.lean` and `LocalBase.lean` choose orthonormal tangent frames
   with injective mixed derivative and a separate normal direction.
2. `Wiggle.lean`, `BLFinal.lean`, and `BLLocal.lean` prove the wiggle-room and
   BL inequalities and their uniform local version. `FrameTransport.lean`,
   `LocalDerivatives.lean`, and `LocalParameters.lean` transport the frames
   continuously and obtain a single testing neighborhood.
3. `SurfaceJacobian.lean` and `SurfaceArea.lean` prove the surface Jacobian and
   area identity. `AlgebraicVolume.lean` and `GeometricIntegral.lean` prove
   the algebraic-volume lemma and geometricBound. `IntegralBound.lean` proves
   integralBoundLemma; `UniformGeometric.lean` and `UniformIntegral.lean`
   make its constant uniform over polynomial coefficients with fixed degrees.
4. `FiberPolynomials.lean`, `ScalarFiberGeometry.lean`, and `FiberModel.lean`
   identify the translated polynomial fibers and all required derivatives
   and tangent spaces. `LocalFiberBound.lean` applies the integral bound.
5. `LocalTesting.lean` translates the supported testing integrals, proves
   vanishing outside the support projection, and establishes the finite global
   testing bound for the actual numerator eta^(d+1) * norm(d_y pi)^d.
6. `LocalFinal.lean` applies the external Gressman criterion.
   `LocalTheorem.lean` supplies the proved testing condition and closes the theorem.

See `LOCAL_FIBER_BOUND.md`, `INTEGRAL_BOUND.md`, `BL_PROOF.md`,
`ALGEBRAIC_VOLUME.md`, `GEOMETRIC_CLAIM.md`, and `GEOMETRIC_BOUND.md` for details.

## External assumptions

The former external Euclidean area formula has been replaced by a proved
theorem. Its independent audit lists only Lean's three standard logical axioms.
The original `External.euclidean_area_formula` name remains as a compatibility
wrapper, but it is no longer an axiom or an external dependency. See
`AREA_FORMULA_PROOF.md` for the proof and `MultilinearRotationalCurvature/AreaFormulaAudit.lean` for
its exact statement and audit. The proof includes rank-deficient derivatives.

The former singular-value interlacing axiom has also been replaced by a
proved theorem. `MultilinearRotationalCurvature/SingularInterlacing.lean` uses the spectral theorem
and a dimension argument, with only Lean's standard logical axioms. The
original `External.singularValues_isometric_restriction_le` name is retained
as a theorem wrapper. See `INTERLACING_PROOF.md` and
`MultilinearRotationalCurvature/InterlacingAudit.lean`.

The former regular-level graph-area axiom is now also a proved theorem.
`MultilinearRotationalCurvature/ManifoldGraphArea.lean` derives it from the weighted Euclidean area
formula, implicit-function charts, tangent Jacobian factorization, and a
countable Borel partition. The independent audit lists only the standard
logical axioms. The original `External.regular_level_graph_area` declaration
is a theorem wrapper with its original hypotheses and conclusion. See
`MANIFOLD_AREA_PROOF.md` and `MultilinearRotationalCurvature/ManifoldAreaAudit.lean`.

The former nonsingular real Bézout assumption has also been removed. Its
original statement is proved by real polynomial interpolation, local inverse
branches, and weighted degree growth, including positive-dimensional zero
components and all degenerate degree/dimension cases. The original
`External.bezout_nonsingular_real` name is now a theorem wrapper. The proof
does not use the previously proposed generic coordinate-ring hypothesis.
See `BEZOUT_PROOF.md` and `MultilinearRotationalCurvature/BezoutAudit.lean`.

The Crofton assumption has now been removed as well. The full original
probability-normalized identity is proved by joint chart measurability,
Tonelli in Euclidean chart coordinates, and the finite positive invariant
average. The original `External.crofton_regular_level_unitBall` is a theorem
wrapper with its original hypotheses and conclusion. No finite-area or
polynomiality hypothesis is added to Crofton. See `CROFTON_PROOF.md`,
[archived Crofton development notes](docs/archive/CROFTON_PROGRESS.md), and `MultilinearRotationalCurvature/CroftonAudit.lean`.

The final theorem depends on one explicit external mathematical interface,
in addition to Lean's standard logical axioms:

- `External.gressman_sufficiency`: Gressman, *Testing conditions for multilinear
  Radon–Brascamp–Lieb inequalities*, arXiv:2201.12201v1, Theorem 1, equations
  (1)–(6), adopted as an explicit hypothesis.

The Gressman interface is the hypersurface sufficiency criterion. It includes
its signed-Lp formulation and the fixed dimensional conversion between
normalized Euclidean Hausdorff measure in the testing integrals and the
unnormalized Hausdorff measure in the existing operator definition. These
conventions are explicit in `External/Gressman.lean`. The coarea weight is
w = eta * norm(d_y pi), giving precisely the testing numerator above. No local
BL, curvature, frame, or testing bound from this manuscript is assumed by
that interface. The testing condition is proved independently of Gressman's axiom.

## Formalization conventions

Polynomiality is an explicit hypothesis. Q uses all exterior-product vectors
Wv, WB e_1, ..., WB e_r; Omega measures the normalized W(v+Bh) image.
The degree of a polynomial system in the volume lemma is the product of
component degrees. Quotients with denominator Omega are extended by zero at
Omega=0. The integral bound uses the regular zero fibers and includes the
cutoff bounds in its estimate constant. Rank and nonvanishing conditions
needed for the local application are derived from the hypotheses of
`localTheorem`.

## Verification

From the repository root, run:

```bash
lake exe cache get
./scripts/verify.sh
```

The script runs the default `lake build` and every `MultilinearRotationalCurvature/*Audit.lean`.
`Verification.lean` is a default build target. It checks the exact axiom list
of `localTheorem` and selected geometric results, and rejects any unapproved
axiom in every imported declaration under the `MultilinearRotationalCurvature` namespace. In
particular, neither `sorryAx` nor `Lean.ofReduceBool` is allowed.

The permitted final dependencies are `propext`, `Classical.choice`,
`Quot.sound`, and `MultilinearRotationalCurvature.External.gressman_sufficiency`. The geometric
results and the local testing bound permit only the first three.

GitHub Actions runs these commands from the pinned dependency manifest.
See the repository README for the workflow and fresh-checkout instructions.
The archived development notes describe earlier intermediate checks and
assumptions; they are not the current verification instructions.
