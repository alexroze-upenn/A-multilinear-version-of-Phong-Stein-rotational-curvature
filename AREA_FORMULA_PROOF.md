# Construction of the injective area formula

The full area formula is now proved as
`MultilinearRotationalCurvature.AreaFormula.euclidean_area_formula` in `AreaFormulaAssembly.lean`.
`External.euclidean_area_formula` is now a theorem wrapping that proof, with
its original interface preserved. The independent axiom audit reports only
`propext`, `Classical.choice`, and `Quot.sound`; no mathematical result from
outside Mathlib and no sorry is used.

The new theorem only requires differentiability, Borel S, and injectivity on S.
It therefore implies the original globally Lipschitz formulation without any
additional rank, smoothness, finiteness, or dimension assumption.

The five proof modules are `AreaFormulaPrelim.lean`, `AreaFormulaMetric.lean`,
`AreaFormulaLinear.lean`, `AreaFormulaBounds.lean`, and `AreaFormulaAssembly.lean`.
`AreaFormulaAudit.lean` prints the full theorem and principal axiom checks.
The density-point and countable-partition arguments adapt S. Gouëzel's
Apache-2.0-licensed Mathlib `MeasureTheory/Function/Jacobian.lean` proof to
rectangular derivatives and Hausdorff target measure.

Write J(A) = sqrt(det(A* A)). The measure H^r below is normalized Euclidean
Hausdorff measure. Source measure is Lebesgue measure in R^r.

## Linear and metric ingredients

Mathlib proves H^r(A(S)) = J(A) |S| for every linear A, including singular A.
It also proves that a K-Lipschitz map increases H^r by at most K^r.
Consequently, if a is injective on S and

    dist(f(x), f(y)) <= K dist(a(x), a(y))    (x,y in S),

then H^r(f(S)) <= K^r H^r(a(S)). Define the map on a(S) by a(x) |-> f(x)
and apply the Lipschitz bound. This works without measurability of S.

J is continuous on the space of linear maps, by the Gram determinant formula.

## Local measure comparison

Suppose A : R^r -> R^n and

    |f(x)-f(y)-A(x-y)| <= delta |x-y|    (x,y in S).

For every epsilon>0 there is delta>0, depending only on A and epsilon,
for which

    H^r(f(S)) <= (J(A)+epsilon)|S|,
    J(A)|S| <= H^r(f(S)) + epsilon |S|.

For the upper estimate when A is injective, choose c>0 such that
|u| <= c|Au|. The relative Lipschitz constant of f with respect to A is
at most 1+c delta. Thus the upper bound is
(1+c delta)^r J(A)|S|, and its coefficient tends to J(A).

The lower estimate is automatic when J(A)=0. Otherwise A is injective,
and the reverse triangle inequality gives

    |f(x)-f(y)| >= (1-c delta)|A(x-y)|.

For c delta<1, f is injective on S and the inverse relative Lipschitz
comparison gives

    (1-c delta)^r J(A)|S| <= H^r(f(S)).

Choose delta so the coefficient is at least max(J(A)-epsilon,0), then add
epsilon |S|. These arguments use inequalities of extended nonnegative reals,
so no finiteness of |S| is assumed in the local comparisons.

For the singular upper estimate, an inverse of A is unavailable. Take singular
coordinates U on the source, with nonnegative singular values sigma_i, and set

    B_t u = ((sigma_i+t)(Uu)_i)_i,    t>0.

Then B_t is an invertible source endomorphism,
|Au| <= |B_t u|, t|u| <= |B_t u|, and J(B_t) -> J(A)=0.
If delta<=t, the relative Lipschitz constant of f with respect to B_t
is at most 2. Hence H^r(f(S)) <= 2^r J(B_t)|S|. Choose t small enough
that 2^r J(B_t)<epsilon and then delta<=t. This covers deficient rank,
including the zero map; dimension zero is covered by the injective case.

## Passage to differentiable maps

Fix epsilon>0. Mathlib's countable decomposition theorem partitions a Borel
set S into Borel pieces S_i, on each of which f is approximated by a linear
map A_i with any prescribed positive tolerance delta(A_i). Choose that
tolerance to satisfy both local comparisons and

    |J(B)-J(A_i)| <= epsilon whenever ||B-A_i|| <= delta(A_i).

The density-point argument proves

    ||Df_x-A_i|| <= delta(A_i) for almost every x in S_i.

This is Mathlib's `ApproximatesLinearOn.norm_fderiv_sub_le` proof generalized
to a different target dimension. Its proof only needs density in the source;
there is no invertibility or target-dimension requirement.

For finite-measure S, sum the local upper bounds and use the almost-everywhere
Jacobian comparison to obtain

    H^r(f(S)) <= integral_S J(Df) + 2 epsilon |S|.

For the reverse inequality use the lower local comparison:

    integral_S J(Df) <= sum_i H^r(f(S_i)) + 2 epsilon |S|.

If f is injective on S the images of the pieces are disjoint. They are Borel
by the continuous injective image theorem, so their measures add to H^r(f(S)).
Let epsilon decrease to zero. Finally partition an arbitrary Borel S into
countably many disjoint finite-measure sets and use countable additivity of
both the image measure and the integral.

This proves the exact original area formula, including infinite area and
rank-deficient derivatives. No additional rank or smoothness hypothesis is
needed. The global Lipschitz assumption in the original interface is allowed,
although the decomposition argument only needs differentiability on S and
continuity there for the image-measurability step.
