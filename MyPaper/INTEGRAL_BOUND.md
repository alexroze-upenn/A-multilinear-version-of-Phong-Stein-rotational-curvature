# Integral bound lemma

Current update: Bézout and Crofton are now proved (`BEZOUT_PROOF.md` and
`CROFTON_PROOF.md`). The integral bound has no external mathematical dependencies.

Update: the former Euclidean area-formula, singular-value interlacing,
and manifold graph-area axioms are now proved from Mathlib. References below
to those external assumptions describe their earlier status. See
`AREA_FORMULA_PROOF.md`, `INTERLACING_PROOF.md`, `MANIFOLD_AREA_PROOF.md`,
and the current `FORMALIZATION.md` axiom list.

`MyPaper/IntegralBound.lean` assembles the proof of
`\ref{integralBoundLemma}`. Its geometric input is the proved polynomial
graph bound; the manuscript's integral estimate is not an assumption.

The statement allows different polynomial systems and tangent dimensions for
each factor. Write `r k = d_k - 1` and `p k = q_k/(d_k+1)`. For every
measurable part `A k` of the regular polynomial fiber in the unit ball where
`W F_k` is nonzero, assume the chosen orthonormal frame is tangent. Positivity
of `Q` and `Ω` on the active supports is derived from the testing inequality:
if every support is nonempty, a vanishing ratio would contradict its positive
left side. If a support is empty, the conclusion follows from a zero factor.
No separate injectivity or radial-separation assumption on `DF_k` is added.

If `0 ≤ η_k ≤ M_k` and the unimodular testing bound

    1 ≤ C ∏_k (Q_k(y_k,W)/Ω_k(y_k,W))^(p_k)

holds for every tuple of points in the active supports, the conclusion is

    ∏_k (∫_{A_k} η_k(y)/‖W F_k(y)‖^(r_k+1))^(p_k)
      ≤ C K ∏_k M_k^(p_k).

Here `K > 0` depends on the polynomial data, dimensions, exponents, and ε,
and is independent of W, the frames, the measurable subsets, and the cutoffs.
The hypothesis has left side 1 because this is the determinant bound for
`|det W| = 1`. The proof in fact applies to every invertible W satisfying
this normalized testing inequality.

`integralBoundLemma_lintegral` uses nonnegative extended integrals. Thus it
does not assume the integrability it is intended to bound. The theorem
`prod_integral_le_of_lintegral_bound` transfers such estimates to ordinary
real integrals for nonnegative kernels, and `integralBoundLemma` provides
the resulting ordinary-real-integral statement above. Surface measure here is normalized
Euclidean Hausdorff measure, consistently with `geometricBound`; changing to
the unnormalized convention costs a fixed dimensional factor.

The intermediate results are:

* `integralBound_jacobian`: the Jacobian claim for arbitrary differentiable F.
* `geometricBound_lintegral`: the localized geometric bound, with no assumed
  integrability and with nonvanishing required only on the integration set.
* `integralBound_kernel_factorization`: cancellation of the Jacobian and Ω.
* `integralBound_inverse_product`: inversion of the testing inequality.
* `ennreal_prod_iSup` and `prod_lintegral_le_of_pointwise_product`: the
  independent-supremum argument, including empty-support and zero cases.

Two implicit details in the printed proof are made explicit: the denominator
in its application of `geometricBound` is Ω (not Q), and the implicit constant
includes the cutoff bounds. No change to the TeX source is made.

This does not yet prove `localTheorem`: choosing and varying the frames,
applying the BL bound uniformly, specializing the polynomial data to the
incidence fibers, and applying Gressman's testing criterion remain separate
steps.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
