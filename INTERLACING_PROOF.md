# Proved upper singular-value interlacing

`MultilinearRotationalCurvature.singularValues_isometric_restriction_le`, in
`MultilinearRotationalCurvature/SingularInterlacing.lean`, proves

    sigma_i(T ∘ I) <= sigma_i(T)

for every natural index i, a continuous linear map T from any finite-dimensional
real inner product space E to R^n, and a linear isometry I : R^r -> E.
It includes deficient rank, dimension zero, and the zero-padded tails.

`MultilinearRotationalCurvature/External/Interlacing.lean` now contains a theorem wrapping this proof,
with the original interface preserved. It no longer declares an axiom.
The independent axiom audit lists exactly `propext`, `Classical.choice`,
and `Quot.sound`. No interlacing, min-max, or other external result is assumed.

## Argument

Mathlib's spectral theorem supplies an orthonormal eigenbasis of T* T, in which

    |Tx|^2 = sum_j sigma_j(T)^2 * coordinate_j(x)^2.

Singular values are decreasing. Thus a vector supported in the first i+1
singular directions of T∘I satisfies

    |T Iu|^2 >= sigma_i(T∘I)^2 |u|^2.

A vector with its first i ambient singular coordinates equal to zero satisfies

    |Tx|^2 <= sigma_i(T)^2 |x|^2.

The first i ambient coordinates of Iu define a linear map from the i+1
coefficient variables of the first subspace to R^i. Dimension forces this map
to have a nonzero kernel vector. The coefficient lift is injective, so the
corresponding u is nonzero. Apply both inequalities to this vector, use
|Iu|=|u|, and cancel the positive quantity |u|^2. Taking nonnegative square
roots gives the claim. If i>=r, the restriction's singular value is already
zero and the inequality follows from nonnegativity.

The source dimension bound r<=dim(E) is derived from the isometry, rather
than added as an assumption. All auxiliary linear maps and dimension arguments
are proved explicitly in Lean.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
