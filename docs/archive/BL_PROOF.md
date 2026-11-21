# WiggleRoomProposition and BLInequalityLemma

## Current verified status

The BLInequalityLemma is now proved by `MultilinearRotationalCurvature.blInequalityLemma`
in `MultilinearRotationalCurvature/BLFinal.lean`, with type `BLInequalityClaim (n := n) r p`.
All six assembly steps described below are complete, including dimension zero.
The general Euclidean area formula is now proved in
`MultilinearRotationalCurvature/AreaFormulaAssembly.lean`, and its old external declaration is a
theorem wrapper. Consequently the BL inequality now depends only on
`[propext, Classical.choice, Quot.sound]`, with no external mathematical
assumption and no `sorryAx`. See `AREA_FORMULA_PROOF.md` for the area proof
and `FORMALIZATION.md` for the final theorem's remaining assumptions.
The sections below retain the development history; references there to an
area-formula axiom describe its former status.

## Machine-checked proof of WiggleRoomProposition

`MultilinearRotationalCurvature/Wiggle.lean`, theorem `wiggleRoomProposition`, proves the proposition
with the original near-affine-plane index condition. It has no `sorry` and
assumes no results from this manuscript. It allows any finite-dimensional real
inner product target and continuous linear maps from normed domains. In the
paper all domains are finite dimensional, so every linear map is continuous.
Injectivity of B is unnecessary for this proposition, so the formalized
implication is slightly more general, not weaker.

The proof uses the compact set of idempotent operators P with norm at most 1.
Every subspace V is represented by its orthogonal projection, whose range is V.
If P_i tends to P, openness of a lower bound on rank gives eventually

    dim(range P) ≤ dim(range P_i).

For each fixed S, express S ∩ range P as the kernel of the restriction of
I-P to S. Openness of a lower bound on rank and rank-nullity then give

    dim(S ∩ range P_i) ≤ dim(S ∩ range P).

These facts are proved in the file, not assumed as Grassmannian facts.
For a sequence of alleged counterexamples with tolerance 1/(i+1), compactness
supplies a convergent subsequence of projections. A normal outside the limit
range eventually fails the near-normal test. For the remaining normals, the
intersection dimension bounds and nonnegative weights bound the offending
sum by the sum at the limit, which is bounded by the limit dimension and then
by the dimensions along the subsequence. This contradicts the counterexamples.
This version does not need to pass a strict inequality through a limsup.

Finally, if ‖h‖<ε and dist(v+Bh,V)<ε, then

    dist(v,V) < (1+‖B‖) ε.

The proof chooses ε = δ/(1+Σ_k ‖B_k‖) using the uniform near-normal tolerance δ.
The identity dim((span v+S)∩V)=1+dim(S∩V), for v∈V and v∉S, is proved separately.

## Definitions for BLInequalityLemma

The definitions used in Lean are

    Q(W) = ‖Wv ∧ WB e₁ ∧ … ∧ WB e_r‖,
    Ω(W) = H^r {W(v+Bh)/‖W(v+Bh)‖ : ‖h‖<ε},
    r = dim E = d-1.

`blQ` uses the norm
determinant of the augmented map, giving the basis-independent exterior volume.
Its domain has the Euclidean product norm (WithLp 2), not the maximum norm on
an ordinary product. `blOmega` uses `Measure.euclideanHausdorffMeasure r`, the standard Euclidean
normalization of Hausdorff measure. Mathlib’s raw `hausdorffMeasure` is
unnormalized and would introduce a dimension-dependent constant.
The full lemma is recorded as the proposition `BLInequalityClaim`.
The definition itself is a statement; its proof is now the theorem
`MultilinearRotationalCurvature.blInequalityLemma` in `BLFinal.lean`.

## Proved parts of the BL argument

`MultilinearRotationalCurvature/BLGeometry.lean` proves that the augmented linear map is injective,
that Q is strictly positive, that the radial parametrization is injective,
and that the radial parametrization is smooth. The positivity and injectivity
use exactly B injective, v outside range B, and W injective.

`MultilinearRotationalCurvature/BLAlgebra.lean` proves the complete discrete flag argument, culminating
in `discreteBLBound`. It proves the coefficient sign from the dimension
condition, the bound obtained by enlarging the cutoff i_k to τ_k, and the
bound for the product of real powers of sums of exponentials. The last step
uses monotonicity of real powers and exp(Σ p_k M_k)≤1, so it does not attempt
to expand noninteger powers as finite sums.

`MultilinearRotationalCurvature/BLAnalytic.lean` treats inverse-power layer cake and the exponential
integral that appears on each flag interval. `MultilinearRotationalCurvature/BLLayercake.lean` now
assembles these into the finite flag sum for the actual affine kernel, including
its integrability, the separation factor, and rewriting by row-rank jumps.
These components are assembled with uniformity, compactness, and homogeneity
in the completed theorem in `BLFinal.lean`.

## Proved surface-area identity (IntegralEqualityClaim)

`MultilinearRotationalCurvature/SurfaceArea.lean`, theorem `surface_area_identity_closedBall`, proves

    Ω(W).toReal / Q(W) = ∫ x in closedBall 0 ε, (‖W(v+Bx)‖^(r+1))⁻¹.

The hypotheses are precisely W injective, B injective, v outside range B,
and ε>0. Thus every invertible W in the manuscript is covered. There is no
additional restriction on B, and r=0 is included. The open-ball version
`surface_area_identity` holds for every real radius. `blOmega_ne_top` and
`blOmega_toReal_pos` prove finiteness and strict positivity, respectively.
The sphere boundary has zero parameter volume, justifying the closed ball.

`SurfaceJacobian.lean` proves the derivative and its norm determinant:

    J(x) = Q(W) / ‖W(v+Bx)‖^(r+1).

The proof establishes determinant-one shears of the augmented map, invariance
under affine translation and adding multiples of the normal, the orthogonal
Gram determinant, and the derivative of normalization. None is assumed.
`SurfaceRegularity.lean` proves global Lipschitz regularity from separation
of the affine plane from zero and integrability on bounded balls.
These two files contain no `sorry` or external assumptions.

The passage from the Jacobian to image area uses **one explicit external
axiom**, `MultilinearRotationalCurvature.External.euclidean_area_formula`, in
`MultilinearRotationalCurvature/External/AreaFormula.lean`. It is the injective specialization of
Daniel Cibotaru and Jorge de Lira, *A note on the area and coarea formulas for
general volume densities and some applications*, arXiv:1305.2968v2,
5 May 2014, Theorem 4.1(a), p. 12:
https://arxiv.org/html/1305.2968v2 . Its hypotheses are source dimension no
greater than target dimension, a Lipschitz map, and a Lebesgue measurable
set; the specialization also requires everywhere differentiability and
injectivity on the set. Every hypothesis is proved at the application.
This is a general external theorem, permitted by the original instructions,
not an assumed lemma from this manuscript. `Audit.lean` prints this dependency
explicitly. The surface identity has no `sorry`.

## Completion of the full Lean proof

The former remaining steps are complete: admissibility cutoffs and rotation
in `BLCutoffs.lean`, local uniformity in `BLUniform.lean`, endpoint/gap algebra
and the discrete bound in `BLGaps.lean`, compact uniformity in `BLCompact.lean`,
and determinant restoration and surface-identity assembly in `BLFinal.lean`.
None of these components was introduced as an axiom or assumed manuscript
lemma. The only nonstandard dependency of the final theorem is the previously
cited general area formula.

## Formalized route to the uniform sublevel estimate

The following argument is now formalized across `BLCutoffs.lean`,
`BLUniform.lean`, `BLGaps.lean`, and `BLCompact.lean`.
At a parameter/frame pair (D₀,U₀), use the flag V_j spanned by the last n-j
columns of U₀. For each k let c_kj be the rank of the first j rows of U₀ᵀB_k.
Choose pivot rows at precisely the rank increases. Since B_k is injective,
there are r_k pivots, and the associated map from its domain to R^{r_k} is
invertible. This selection and its prefix-rank property are now formalized in
`BLRows.lean`. The same pivots stay invertible, with a uniformly bounded inverse,
in a neighborhood of (D₀,U₀).

Define τ_k using the existence of h in the CLOSED ε₀-ball with

    dist(v_k+B_k h,V_j) ≤ ε₀/2.

This implies the manuscript's strict index condition at ε₀ by approximating h
from the interior. Hence its dimension hypothesis applies to these τ_k.
The zero-dimensional subspace condition and p_k>0 imply τ_k<n.
For j=τ_k+1 the affine plane on the closed ball is separated from V_j by
more than ε₀/2. This separation persists locally, even as ε changes: compare
h with ε₀ h/ε. Thus g(h)=‖D Uᵀ(v+Bh)‖ is bounded below by

    a exp(λ_{τ_k+1}),

where a>0 is uniform in this neighborhood.

The pivot coordinate change and ‖h‖≤ε imply, uniformly,

    |{h : ‖h‖≤ε, g(h)≤exp(t)}|
      ≤ C Π_{j at a pivot} min(1,exp(t-λ_j)).

On λ_{i+1}≤t≤λ_i this equals

    C exp(-Σ_{j≤i}(c_kj-c_k,j-1)(λ_j-t)).

One may first replace a by min(a,1). In layer cake substitute t=s+log a.
Monotonicity of the sublevel measure bounds it by the same measure at s, at
the cost a^{-d_k}, and the lower integration threshold becomes exactly
λ_{τ_k+1}. This justifies the truncation to i=0,…,τ_k without silently
ignoring an additive shift in t. Integrating each interval using c_ki≤d_k-1
then gives the manuscript's exponential terms.

These local bounds use the ranks and index sets at the CENTER (D₀,U₀), while
the singular values may vary arbitrarily. The dimension inequality at that
center therefore gives the coefficient bound used in `discreteBLBound`.
Compactness of K times O(n) supplies a finite cover of these neighborhoods.
This avoids claiming that rank-dependent constants are automatically locally
bounded when the ranks change. `local_uniform_layercake` proves the local
bounds with frozen center data; `compact_normalized_kernel_product` supplies
the finite-cover conclusion.


## Anisotropic sublevel estimate in independent row coordinates

`MultilinearRotationalCurvature/BLSublevel.lean` proves the coordinate rectangle argument and the
anisotropic estimate. `anisotropic_affine_sublevel` gives the sharp rectangle
bound; `anisotropic_affine_sublevel_normalized` gives the truncated-exponential
product; `anisotropic_affine_sublevel_exists_constant` supplies a finite positive
real constant uniform in the affine offset, threshold, and singular values.
The file compiles with Lean 4.36.0-rc1, with no `sorry`. A separate import and
`#print axioms` check for all five geometric/measure theorems reports exactly
`[propext, Classical.choice, Quot.sound]`; no external axiom is used.
For an invertible selected-row coordinate map A, write

    g(h) = ‖(exp(λ_i) (v_i + (Bh)_i))_i‖₂,
    A(h)_j = (Bh)_{pivot(j)},
    M = ‖A‖ ε.

The estimate is

    volume {h : ‖h‖ ≤ ε, g(h) ≤ exp(t)}
      ≤ |det A⁻¹| Π_j [2 min(M, exp(t-λ_{pivot(j)}))]
      ≤ C Π_j min(1, exp(t-λ_{pivot(j)})),
    C = |det A⁻¹| [2 max(1,M)]^r.

Indeed, in y=Ah coordinates, the ball gives |y_j|≤M and the weighted
Euclidean norm gives |v_{pivot(j)}+y_j|≤exp(t-λ_{pivot(j)}).
For each coordinate use the first interval if M is the smaller radius, and
the second interval otherwise. Their product contains the sublevel set and
has the asserted volume. Applying the ordinary linear change of variables
proves the first inequality. The scalar inequality
min(M,δ)≤max(1,M)min(1,δ), for δ≥0, proves the second.
This argument includes r=0 and adds no external area-formula assumption.

Mathematically, the flag-adapted rows are obtained by scanning the rows in
order and retaining a row exactly when it increases their span. Injectivity
of B implies that the retained rows form a basis of the domain dual, hence
A is invertible. If c_i is the rank of the first i rows, there are exactly
c_i retained rows among those rows. On an interval where the first i
singular exponents satisfy λ_j≥t and all remaining exponents satisfy λ_j≤t,
the product above is therefore

    exp(-Σ_{j≤i} (c_j-c_{j-1})(λ_j-t)).

The coordinate-level estimate in `BLSublevel.lean` takes A as input, but
`BLRows.lean` now constructs A and the pivots from injectivity alone and
applies that estimate automatically. `BLLayercake.lean` now rewrites the
product into the displayed flag-interval exponential and integrates it.
Uniform neighborhood control of A and its inverse remains part of the
compactness work.

## Proved automatic flag-adapted row selection

`MultilinearRotationalCurvature/BLRows.lean` completes the formerly missing row-selection step:

- `exists_prefix_basis` constructs a linearly independent subset of any
  finite ordered vector family whose intersection with each prefix spans
  exactly the same subspace as that prefix. The proof scans the rows, retaining
  the next row if it is outside the existing span and otherwise skipping it.
- `coordinateRows_span_top` proves that the rows of an injective B span its
  entire domain dual, by separation of nonzero domain vectors.
- `exists_flag_row_coordinates` constructs an invertible map A and an injective
  pivot index map with A(h)_j=(Bh)_{pivot(j)}. For every q≤n it proves

      rank(span of the first q rows of B)
        = card {j : Fin r | pivot(j) < q}.

  Thus the selected rows are adapted to all prefixes simultaneously. Their
  enumeration need not be increasing, since the sublevel product is unchanged
  by permutation.
- `anisotropic_affine_sublevel_of_injective` connects this construction to the
  proved volume estimate. Given only B injective and a fixed radius ε, it
  produces the flag-adapted pivots and a positive finite real constant C, with
  the sublevel bound for every affine offset, threshold, and singular-value
  vector. No supplied row selection or coordinate equivalence is required.

The file compiles with Lean 4.36.0-rc1, including dimension zero. A separate
import and axiom audit of all four theorems reports exactly
`[propext, Classical.choice, Quot.sound]`. There is no `sorry`, no extra axiom,
and no dependence on the external area formula. The library root imports
`BLRows`, and `Audit.lean` includes these four dependency checks.


Validation environment note (2026-10-21): normal dependency imports showed
heavy repeated disk paging. Identical copies of the required compiled artifacts
(including `.ir.sig` files) in `/tmp/bl-lean-cache`, and the runtime library in
`/tmp/bl-lean-libs`, restored short proof-check runs. The installed toolchain
and original dependency artifacts were not modified. The new module was checked
and its `.olean` written using:

    env LD_LIBRARY_PATH=/tmp/bl-lean-libs LEAN_MAIN_USE_THREAD=0 \
      LEAN_PATH=/tmp/bl-lean-cache lean -j1 \
      -o .lake/build/lib/lean/MultilinearRotationalCurvature/BLSublevel.olean MultilinearRotationalCurvature/BLSublevel.lean

A separate file importing `MultilinearRotationalCurvature.BLSublevel` printed the axiom dependencies
using `LEAN_PATH=.lake/build/lib/lean:/tmp/bl-lean-cache`. These temporary cache
paths are an environment workaround, not additional mathematical assumptions.


The same workaround checked and compiled `MultilinearRotationalCurvature/BLRows.lean`, with
`LEAN_PATH=.lake/build/lib/lean:/tmp/bl-lean-cache`, and a separate import
of that module verified the four new axiom reports.


## Proved layer-cake flag bounds

`MultilinearRotationalCurvature/BLLayercake.lean` proves the layer-cake assembly. In zero-based row
indices, set

    c(q) = rank of the first q rows of B,
    S(q) = Σ_{i<q} (c(i+1)-c(i)) λ_i,
    d = r+1,
    g(x) = ‖(exp(λ_i) (v_i+(Bx)_i))_i‖₂.

`affine_layercake_bound` assumes only B injective, fixes ε, and constructs
C>0. For every v, every nonincreasing singular-exponent vector λ, every
τ∈Fin n, and every 0<a≤1 satisfying

    a exp(λ_τ) ≤ g(x)  whenever ‖x‖≤ε,

it proves integrability of g⁻ᵈ on the closed ε-ball and

    ∫_{‖x‖≤ε} g(x)^(-d) dx
      ≤ a^(-d) d C Σ_{j≤τ} exp(-S(j) - (d-c(j)) λ_j).

C depends on the fixed B and ε, not on v, λ, τ, or a. The cutoff's geometric separation hypothesis is explicit in this theorem; it is
derived from admissibility in `BLCutoffs.lean` and made locally uniform in
`BLUniform.lean`.

The formalized components are:

- `inverse_power_log_layercake`: logarithmic layer cake, using t↦exp(-t)
  and the one-dimensional change-of-variables theorem. It allows positivity
  only almost everywhere, as needed for restricted volume on the ball.
- `inverse_power_log_layercake_truncated`: an almost-everywhere lower bound
  truncates the t-integral. The endpoint is handled as a null singleton.
- `finite_flag_tail_bound` and `exists_flag_interval`: every t above the
  cutoff lies in a retained flag interval. A finite sum of explicit measurable
  exponential tails dominates the integrand. Integrating this majorant
  assembles all intervals without assuming measurability of a distribution
  function or silently dropping any endpoint contribution.
- `pivot_product_on_flag_interval`, `pivotCount_increment`,
  `pivotWeight_eq_count_jumps`, and `pivotWeight_eq_flagWeight`: exact
  conversion of the truncated pivot product to prefix-rank exponents.
- `layercake_pivot_bound`: the truncated finite sum. Since c(j)≤r and
  d≥r+1, each tail's denominator d-c(j) is at least one; there is no
  logarithmic loss.
- `layercake_pivot_bound_shifted`: replacing g by g/a accounts exactly for
  a^(-d). Since a≤1, the rescaled sublevels are contained in the original
  sublevels at the same threshold. Thus the shifted cutoff is justified.
- `layercake_pivot_integral_bound` and `affine_layercake_bound`: conversion
  to the real integral and application to the actual affine kernel, with
  finite nonnegative-integral bounds proving genuine integrability.

The file is imported by the library root, and `Audit.lean` prints the central
new axiom dependencies. Validation uses the same temporary copied-artifact
workaround described above. This result does not assert uniformity as B or
the orthogonal frame varies and does not complete `BLInequalityClaim`.


Layer-cake validation: `BLLayercake.lean` compiled without warnings, the
library root `MultilinearRotationalCurvature.lean` compiled with the new import, and the complete
`MultilinearRotationalCurvature/Audit.lean` check exited successfully. All eight newly audited
layer-cake/rank-weight theorems report exactly
`[propext, Classical.choice, Quot.sound]`, including `affine_layercake_bound`.
They depend on neither `sorryAx` nor the external area formula. The audit
continues to report the pre-existing `sorryAx` only for `localTheorem`, and
the declared area-formula axiom for the surface-area theorems.

## Step 1 completed: singular coordinates and determinant normalization

`MultilinearRotationalCurvature/BLSpectral.lean` proves `exists_singular_norm_coordinates` using
Mathlib's spectral theorem for W*W. It constructs an orthogonal coordinate
map U and decreasing positive singular values σ, with

    ‖W x‖ = ‖(σ_i (U x)_i)_i‖₂,
    |det W| = Π_i σ_i.

`exists_normalized_singular_coordinates` separates the common scale s>0,
producing decreasing real λ_i satisfying

    Σ_i λ_i = 0,
    |det W| = s^n,
    ‖W x‖ = s ‖(exp(λ_i) (U x)_i)_i‖₂.

`determinant_one_singular_coordinates` removes the scalar when |det W|=1.
`normalized_affine_kernel` gives the inverse-power affine kernel identity
with factor s^(-d), directly in the layer-cake interface, and
`orthogonal_kernel_invariant` handles left orthogonal factors. All results
include dimension zero. The module compiles without warnings, and a separate
import/axiom audit reports exactly `[propext, Classical.choice, Quot.sound]`
for all five theorems. No new axiom or `sorry` is used.

## Step 2 completed: admissibility cutoffs and separation

`MultilinearRotationalCurvature/BLCutoffs.lean` proves the trailing-coordinate flag dimension,
its annihilator description, and the identity

    rowRank(B,q) + dim(range B ∩ trailingFlag(q)) = r.

It proves that the robust closed-ball test at tolerance ε/2 implies the
original strict open-ball test at tolerance ε. Admissibility at zero,
together with p_k>0, rules out the last near-flag test. Consequently every
plane has a largest active prefix τ_k<n; the next flag is separated from
the entire closed parameter ball by more than ε/2.

`infDist_trailingFlag_le_weighted_norm` converts this geometric separation
into the lower norm bound consumed by layer cake, with positive factor
min(1,ε/2), independently of the decreasing singular exponents.
`admissible_nearFlag_dimension` and `admissible_flag_cutoffs` prove the
weighted rank inequalities for these cutoffs. `admissible_rotate` proves
orthogonal invariance of admissibility, and
`admissible_orthogonal_cutoffs` supplies the full interface in any frame.

The module compiles without warnings. Separate axiom checks of the eight
central theorems report exactly `[propext, Classical.choice, Quot.sound]`.
There are no new axioms or `sorry`. Local uniformity with fixed center
pivots/cutoffs is proved separately in step 3, not assumed by these results.

## Step 3 completed: local uniformity with frozen center data

`MultilinearRotationalCurvature/BLUniform.lean` proves `local_uniform_sublevel`: a fixed invertible
center row selection stays invertible nearby, with one sublevel constant.
The proof controls its determinant away from zero and bounds the operator
norm and varying radius. No new greedy selection is made nearby, so changes
in other prefix ranks cause no unjustified continuity assertion.

`local_uniform_separation` compares the center and nearby balls through the
fixed unit ball. Small changes in v and in εB preserve strict separation.
`local_uniform_admissible_data` combines the estimates for all planes, keeping
all pivots, cutoffs, and rank/dimension inequalities at the admissible center.

`local_uniform_layercake` supplies positive constants M_k and a neighborhood
on which every affine-kernel integral is bounded by M_k times the flag sum
whose rank weights and cutoffs belong to the center. It is uniform in all
decreasing singular-exponent vectors. Applying this result to rotated data
uses the orthogonal invariance from step 2; the global compact-frame image
and finite cover belong to step 5.

The file compiles without warnings; separate audits of these four theorems
report only `[propext, Classical.choice, Quot.sound]`. No new axioms or `sorry`
are used.

## Step 4 completed: singular gaps and the discrete product bound

`MultilinearRotationalCurvature/BLGaps.lean` proves the gap telescoping and determinant-normalized
mean identities, followed by the exact summation-by-parts conversion of
rank-weighted endpoints to the coefficient expression in `discreteBLBound`.
It supplies the nonnegative gaps, the normalized dimension coefficients,
and verifies every active/selected cutoff implication.

`flag_sums_product_le` bounds the weighted product of the truncated flag
sums by Π_k n^(p_k). Missing terms are handled by enlarging each finite sum
using the endpoint at min(j,τ_k), so no noninteger power is expanded.

`local_normalized_kernel_product` combines this with step 3. For n>0 and
Σ p_k(r_k+1)=n, the weighted product of the actual affine inverse-power
integrals is bounded on a neighborhood of each admissible center, uniformly
for all decreasing λ with Σ λ=0. The theorem constructs a positive local
constant. Dimension zero is discharged separately in the final assembly.
The module compiles without warnings, and the three principal axiom audits
report only `[propext, Classical.choice, Quot.sound]`.

## Step 5 completed: one bound on the compact set and every frame

`MultilinearRotationalCurvature/BLCompact.lean` models orthogonal frames as norm-preserving
continuous linear endomorphisms. It proves this set is closed and contained
in the unit operator ball, hence compact in finite dimension, and proves
that each such operator is an orthogonal equivalence.

The rotation map on parameters and operators is continuous. Its image of
K times this compact frame set is therefore compact and consists entirely
of admissible parameters. `compact_uniform_bound` extracts a finite open
subcover from the local bounds, including the empty-set case.

`compact_normalized_kernel_product` constructs one positive constant valid
for every D∈K, every orthogonal frame, and every ordered λ with Σλ=0.
It compiles without warnings and uses no additional axioms or `sorry`.
Final assembly with the surface identity and general determinant scale is
completed in step 6.


## Step 6 completed: the full BLInequalityLemma

`MultilinearRotationalCurvature/BLFinal.lean` proves two final results:

- `compact_weighted_kernel_bound` restores the arbitrary determinant scale.
  From the normalized singular coordinates it obtains s>0 with |det W|=s^n.
  Each plane integral contributes s^(-d_k); the weighted product contributes
  s^(-Σ p_k d_k)=s^(-n), cancelling the determinant exactly. This theorem's
  audit reports only `[propext, Classical.choice, Quot.sound]`.
- `blInequalityLemma` has type `BLInequalityClaim (n := n) r p` and proves
  precisely the statement encoded in `BLGeometry.lean`. It uses
  the closed-ball surface identity, positivity of Q and Ω, and reciprocal
  real-power products to put the kernel bound in the manuscript's form.
  The n=0 case is proved directly: admissibility rules out every plane
  index, and the zero-dimensional determinant is one.

The final theorem's audit reports exactly
`[propext, Classical.choice, Quot.sound, MultilinearRotationalCurvature.External.euclidean_area_formula]`.
There is no `sorryAx` and no other extra axiom. The existing area formula is
the same general external theorem documented above; no manuscript-specific
claim has been assumed. The library root and `Audit.lean` include all six
new assembly modules and their principal checks.

Final verification (2026-10-21): each of the six assembly modules compiled
without warnings. The library root `MultilinearRotationalCurvature.lean` compiled successfully with
all six imports. The complete `MultilinearRotationalCurvature/Audit.lean` check exited successfully,
confirming that `compact_weighted_kernel_bound` has only the three standard
axioms and that `blInequalityLemma` adds exactly the existing general
area-formula axiom. The later completed `localTheorem` now has no `sorryAx`
dependency either; its final status is recorded in `FORMALIZATION.md`.
