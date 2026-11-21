# Proved Crofton identity for regular C¹ level sets

`MultilinearRotationalCurvature.Crofton.crofton_regular_level_unitBall`, in `MultilinearRotationalCurvature/CroftonFull.lean`,
proves the exact statement formerly declared as an axiom. The compatibility
name `MultilinearRotationalCurvature.External.crofton_regular_level_unitBall` now wraps this theorem.

For every m≤N, it supplies a positive real C and a probability measure μ on
`CroftonParameters N m`, chosen before F, such that every C¹ map
F:R^N→R^(N-m) satisfies

    H^m(regularZeroSet F ∩ ball(0,1))
      = ofReal C * integral_p #(transverseSlice F p) dμ.

The measures, regularity condition, unit ball, transverse-slice predicate,
and quantifier order are unchanged. No polynomiality, finite-area,
finite-intersection, positive-dimension, or additional rank hypothesis is
introduced. Both sides may be infinite.

## Construction and proof

The sampling measure is the pushforward of two independent uniform Lebesgue
probabilities: one on the Frobenius unit ball of m×N real matrices and one
on the unit ball of offsets in R^m. The norm estimate for matrix operators
shows that offsets outside the unit ball cannot intersect the ambient
unit ball for almost every sampled matrix.

Steps 1–4, detailed in [archived Crofton development notes](docs/archive/CROFTON_PROGRESS.md), establish regular-fiber counting
in equal dimensions, its transfer to regular-level charts, orthogonal
invariance, and a finite positive dimensional constant kappa for the averaged
tangent projection Jacobian.

The final integration is carried out in chart coordinates. For a Borel
piece S in one chart phi, the fiber-counting formula is

    integral_t n(A,t) dt
      = integral_u abs(det(matrixMap(A) composed with Dphi_u)) du.

The determinant integrand is jointly measurable in A and u: the derivative
map is Borel measurable and composition and determinant are continuous.
Tonelli applies to the matrix probability and restricted Euclidean Lebesgue
measure. The tangent Jacobian factorization and step-4 average give

    integral_A integral_t n(A,t) dt dρ(A) = ofReal(kappa) * H^m(S).

This uses no sigma-finiteness assertion about lower-dimensional Hausdorff
measure on the whole ambient space. Infinite surface area is handled by
nonnegative integrals throughout.

Let beta be the finite positive volume of the offset unit ball. Integrating
with respect to the offset probability contributes beta^-1. Hence, with
alpha = beta^-1 * ofReal(kappa),

    integral_p n(p) dμ(p) = alpha * H^m(S).

The same formula extends to the whole regular unit-ball locus by a countable
disjoint Borel chart partition. Counts add pointwise over disjoint pieces;
nonnegative integrals and measures add over the same partition. Joint
measurability of the piece counts justifies interchanging the sum and integral.
Since alpha is finite and strictly positive, it can be inverted even when
H^m(S) is infinite. The formal real constant is `(alpha^-1).toReal`,
equivalently the positive real normalization beta/kappa.

## Measurability and open chart domains

The parameter-counting lemmas now include open-domain C¹ families. They use
the augmented map `(a,u) ↦ (a,F(a,u))` and prove that its derivative is
nonsingular exactly when the derivative in u is nonsingular.

`CroftonChartMeasurable.lean` applies them to `(A,u) ↦ matrixMap(A)(phi(u))`.
The family is C¹ on the actual open chart domain; no globally C¹ extension
of phi is assumed. This gives joint measurability of the count in (A,t).
The continuous operator-coordinate map, a right inverse of `matrixMap`,
then gives Borel measurability on the exact `CroftonParameters` type.

## Final modules

- `CroftonChartMeasurable.lean`: joint transverse-count measurability.
- `CroftonChartTonelli.lean`: matrix/Euclidean-chart Tonelli identity.
- `CroftonNormalization.lean`: offset probability normalization and chart average.
- `CroftonFull.lean`: countable chart assembly and the original Crofton theorem.
- `External/Crofton.lean`: proved compatibility interface.

`RegularLevelDefs.lean` and `RegularChartCalculus.lean` separate the pure
tangent/chart machinery from its algebraic-volume applications. This removes
the former circular import path through Crofton. Public names and statements
of the extracted definitions and lemmas are preserved.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
