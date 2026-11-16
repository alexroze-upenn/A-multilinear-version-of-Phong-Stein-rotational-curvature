# What is formally verified?

The entry point is [`MyPaper.localTheorem`](MyPaper/LocalTheorem.lean).
It proves the polynomial version of the manuscript's first theorem relative
to the explicitly stated Gressman sufficiency criterion. The smooth,
nonpolynomial theorems later in the manuscript are outside this formalization.

## Hypotheses and quantifiers

Choose a positive ambient dimension `n`, a finite family of real polynomial
functions `π k : ℝⁿ × ℝⁿ → ℝ`, a common point `x`, fiber points `y k`, and
positive real exponents `q k`. `LocalHypotheses π x y q` says:

- Each `(x,y k)` lies on the zero set, and both the x-normal and the
  y-differential are nonzero.
- With `d k` the dimension of the curvature space, the scaling equation is
  `∑ k, q k * d k / (d k + 1) = n`.
- For every linear subspace V, the weighted dimensions of the intersections
  of V with the curvature spaces satisfy the manuscript's subspace inequality;
  the summand is present only when the x-normal belongs to V.

There exists a radius `r > 0`, chosen before the cutoffs. For every family
of smooth, compactly supported, nonnegative cutoffs `η k` supported in
`ball (x,y k) r`, there is a finite estimate constant C such that the
multilinear integral of `∏ k |T_k f_k|^(q k)` is bounded by
`C * ∏ k ‖f_k‖_(p_k)^(q k)`, where `p_k = (d k + 1) / d k`.
The inputs are real-valued functions in the specified Lp spaces. The constant
may depend on the cutoffs but is independent of the input functions.

The precise statement, including all measures and extended-real powers, is
in the Lean source. The table below locates every definition used by it.

## Manuscript to Lean

| Manuscript object | Lean declaration | Source |
| --- | --- | --- |
| Euclidean space ℝⁿ | `Space n` | [Basic.lean](MyPaper/Basic.lean) |
| Polynomiality in x and y | `IsPolynomial` | [LocalDefinitions.lean](MyPaper/LocalDefinitions.lean) |
| x-normal | `xNormal` | LocalDefinitions.lean |
| y-differential and mixed derivative | `yDifferential`, `mixedDifferential` | LocalDefinitions.lean |
| Curvature space and its dimension | `localCurvatureSpace`, `curvatureDimension` | LocalDefinitions.lean |
| Regular zero fiber | `regularFiber` | LocalDefinitions.lean |
| Surface measure and operator | `fiberMeasure`, `radonTransform` | LocalDefinitions.lean |
| Scaling and subspace conditions | `LocalHypotheses` | LocalDefinitions.lean |
| Input exponents and estimate | `inputExponent`, `LocalEstimate` | LocalDefinitions.lean |
| First theorem, polynomial case | `localTheorem` | [LocalTheorem.lean](MyPaper/LocalTheorem.lean) |

Polynomiality was confirmed by the author as a required hypothesis of the
first theorem. [FORMALIZATION.md](FORMALIZATION.md) records the other
clarifications and corrections used by the formalization. The supplied
[manuscript](paper.tex) has a stable filename and normalized trailing whitespace. Its mathematical
text has not been rewritten to incorporate those clarifications.

## Trust boundary

[`External/Gressman.lean`](MyPaper/External/Gressman.lean) contains the only
external mathematical axiom: the hypersurface sufficiency specialization of
Philip T. Gressman's *Testing conditions for multilinear
Radon–Brascamp–Lieb inequalities*, arXiv:2201.12201v1, Theorem 1,
equations (1)–(6). Its documentation states the weight conversion, signed-Lp
extension, and fixed dimensional measure normalization included in the
adopted assumption. Identification of that precise interface with the
published theorem is a mathematical review task; Lean proves the result
relative to the interface as written.

All local testing estimates, BL inequalities, area identities, the algebraic
volume bound, Bézout, and Crofton are proved. The other files under
`MyPaper/External` are compatibility theorem wrappers, not axioms.

[`Verification.lean`](Verification.lean) enforces the dependency policy.
The final theorem has exactly `propext`, `Classical.choice`, `Quot.sound`,
and `MyPaper.External.gressman_sufficiency` as axioms. The three former names
are Lean's standard logical axioms. Neither `sorryAx` nor evaluation-based
axioms such as `Lean.ofReduceBool` are allowed.
