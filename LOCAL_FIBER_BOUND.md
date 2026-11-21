# Local theorem: translated geometry and fiber integral bound

Steps 1 through 4 of the remaining local-theorem proof are complete.

`MultilinearRotationalCurvature/FiberModel.lean` identifies the translated polynomial equation
with the incidence equation, its normal polynomial system with the x-gradient,
and its derivative with the mixed derivative at the translated point. It proves
membership in the regular zero locus and equality of the regular tangent space
with the kernel of the y-differential.

`MultilinearRotationalCurvature/LocalFiberBound.lean` proves `local_fiber_integral_bound` directly from
the original polynomiality and `LocalHypotheses` assumptions. It supplies positive
constants R, C, K, chosen before the outer parameter x, determinant-one W, or
bounded nonnegative numerator rho. The bound is

    product_k (integral_{A_k(x)} rho_k(u) / |W normal_k(x,y0_k+u)|^d_k) ^ p_k
      <= ofReal(C*K) * product_k ofReal(M_k)^p_k,

where p_k = q_k/(d_k+1), d_k is the base-point curvature dimension, the measure
is normalized Euclidean Hausdorff measure of dimension n-1, and

    A_k(x) = {u : y0_k+u is in the regular incidence fiber at x,
                  dist((x,y0_k+u),(x0,y0_k)) < R}.

The proof obtains the testing bound from the local BL estimate and applies
`integralBoundLemma_lintegral_degree`. The polynomial degree budget is independent
of x. Tangency is verified even if another localized fiber is empty; no choice
of points from all fibers is needed for that verification. Invertibility of W
and the regular-fiber definition give the required nonvanishing.

Both modules compile without `sorry`. `MultilinearRotationalCurvature/LocalFiberAudit.lean` checks their
axiom dependencies. The geometry identifications use only Lean's standard logical
axioms. The integral bound now has no external mathematical dependencies;
Bézout and Crofton are both proved (see `BEZOUT_PROOF.md` and `CROFTON_PROOF.md`).
The formerly external Euclidean area formula, singular-value interlacing, and
manifold graph-area formula are proved from Mathlib; see
`AREA_FORMULA_PROOF.md`, `INTERLACING_PROOF.md`, and `MANIFOLD_AREA_PROOF.md`. It adds
no external assumption and does not use Gressman's theorem.

`MultilinearRotationalCurvature/LocalTesting.lean` completes steps 3 and 4:

- `testing_integral_translate` restricts a supported numerator's full fiber
  integral to the support ball and translates it to `translatedLocalFiber`.
- `testing_integral_zero_outside` proves vanishing outside the projection of
  that support ball, including its boundary.
- `local_global_testing_bound` applies the uniform translated integral bound
  to obtain a finite testing constant valid for every outer parameter x.
- `local_surfaceTestingCondition` specializes the numerator to
  eta^(d+1) * norm(d_y pi)^d. Continuity and compact support give a uniform
  bound for this numerator; its support is contained in that of eta.

These proofs compile without sorry. Their axiom audit lists only standard
logical axioms, with no remaining external geometric interface;
Gressman's sufficiency theorem is not used to prove its own testing condition.
No assumption has been added to the local theorem's hypotheses.

The external Gressman criterion is now applied in `LocalFinal.lean`,
and `LocalTheorem.lean` closes the full theorem without sorry. See
`FORMALIZATION.md` for the final audit and external assumptions.
