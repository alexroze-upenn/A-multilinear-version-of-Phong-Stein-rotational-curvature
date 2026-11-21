# Proved graph area on a regular C¹ level set

`MultilinearRotationalCurvature.ManifoldGraph.regular_level_graph_area`, in
`MultilinearRotationalCurvature/ManifoldGraphArea.lean`, proves the original graph-area interface.
`MultilinearRotationalCurvature/External/ManifoldArea.lean` now wraps that proof as a theorem instead
of declaring an axiom. Its hypotheses and conclusion are unchanged.

The independent audit lists only `propext`, `Classical.choice`, and `Quot.sound`.
In particular, the proof uses no external area formula, interlacing, Crofton,
Bezout, or Gressman assumption, and has no sorry dependency.

## Exact statement

For q+m=N, a C¹ map P : R^N -> R^q, an open U, and G : R^N -> R^n
which is C¹ on U, put

    V = {x : P(x)=0 and DP_x is surjective},
    J(x) = normDet(u |-> (u,DG_x u) on ker DP_x).

Then, with normalized Euclidean Hausdorff measure,

    integral_{V intersect B_1 intersect U} J(x) dH^m(x)
      = 2^m H^m({(x,G(x))/2 : x in V intersect B_1 intersect U}).

No finite-area, integrability, global Lipschitz, or further rank assumption
is needed. Dimension zero and infinite measures are included.

The intermediate theorem `regular_graph_area` is stronger: it applies to
any Borel subset S of V, with G merely differentiable at every point of S,
and identifies the integral with the unscaled graph's area.

## Proof modules

1. `AreaFormulaWeighted.lean` derives the weighted rectangular area formula
   from the previously proved Euclidean set-area formula. Measure transport
   through measurable embeddings permits arbitrary nonnegative weights. The
   density is the norm determinant of the ordinary derivative, whose
   measurability follows from Mathlib's measurable-fderiv theorem.
2. `ManifoldGraphLocal.lean` computes the graph differential and proves

       J(graph composed with phi) = J(phi) * J_tangent(graph).

   It codomain-restricts Dphi to ker DP and uses the proved normDet composition
   identity for equal intermediate dimensions. The tangent dimension is m
   by surjectivity of DP and rank-nullity. No derivative-injectivity assumption
   on phi is introduced for this identity. The module also proves the local
   chart graph-area formula and the exact half-scaling identity.
3. `RegularLevelCharts.lean` constructs an actual C¹ chart around every
   regular point using Mathlib's complemented-kernel implicit function theorem.
   A neighborhood is chosen where the inverse chart is C¹, the derivative
   of P stays surjective, and the partial-homeomorphism identities hold.
   The chart image is exactly the regular zero set intersected with an open
   ambient neighborhood. Chart injectivity is proved from its coordinate map.
4. `ManifoldGraphCharts.lean` differentiates P composed with the chart to
   prove tangency, then establishes graph area on every Borel subset contained
   in a chart. Pullbacks are Borel by continuity on the open chart domain.
5. `ManifoldGraphArea.lean` extracts a countable chart cover by second
   countability and partitions the integration set into disjoint Borel pieces.
   It sums the chart identities. The graph images are Borel and disjoint
   because the graph map is continuous on each piece and injective. Countable
   additivity applies even when the area is infinite. Finally the proved
   homothety identity supplies the factor 2^m.

The weighted measure-transport argument adapts the Apache-2.0-licensed
Mathlib `MeasureTheory/Function/Jacobian.lean` proof by S. Gouëzel.
All geometry and chart construction here is proved in Lean.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
