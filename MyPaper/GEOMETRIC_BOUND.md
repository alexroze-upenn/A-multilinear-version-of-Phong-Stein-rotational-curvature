# Proposition geometricBound

`MyPaper.geometricBound`, in `MyPaper/GeometricIntegral.lean`, proves

    ∫_{V∩B₁} J_E G(x) / Ω_E(x,W) dHᵐ(x) ≤ C,

uniformly over invertible W and every tangent-subspace choice E for which
the integrand is integrable. Here V is the regular zero locus of a polynomial
system P with q+m=N, F is represented by ambient polynomials, G=WF/‖WF‖,
and E is parametrized by an isometry from R^r, with r=d−1. Restricting ambient
polynomial representatives to the tangent space gives the differentials used
in the proposition. No measurability of the frame field itself is assumed;
the hypothesis is integrability of the resulting scalar integrand.

The author explicitly authorized F≠0 on V, injectivity of DF_x|E_x, and the
zero extension when Ω_E=0. All three are reflected in the formalization.
`geometricJacobian_zero_of_area_zero` proves that J_E G=0 when Ω_E=0.
`geometricOmega_ne_top` proves Ω_E finite under the requested injectivity
condition, including affine planes containing the origin. Thus Ω.toReal does
not discard infinite mass under the proposition's hypotheses. The integral
estimate with zero extension is actually valid even without the injectivity
hypothesis; the formal statement retains the author-requested condition.

## Proof

1. The earlier lower claim yields

       J_E G / Ω_E ≤ c(r,ε)⁻¹ ∏ max(1,τ_j).

   `GeometricQuotient.lean` proves the cancellation of the min/max products,
   deals with zero singular values, and proves that a vanishing Ω forces a
   vanishing Jacobian. These are proved without external assumptions.
2. Interlacing compares singular values on E to those on the full tangent
   space. `GraphJacobian.lean` proves the graph Jacobian identity from its
   Gram determinant and bounds the truncated product by that Jacobian.
3. `GraphPolynomials.lean`, `GraphRegularity.lean`, and `GraphPatchVolume.lean`
   explicitly construct n polynomial patches covering the normalized graph.
   On the patch where (WF)_j≠0, the equations are P=0, the sphere equation,
   and the n−1 cross-product equations using index j. The derivative in the
   sphere coordinates is invertible; combining it with DP gives full target
   rank. Every regularity and polynomial-evaluation assertion is proved.
4. Scale the graph by 1/2. Since ‖x‖<1 and ‖G(x)‖=1, it lies in the ambient
   unit ball. The previous algebraic-volume lemma bounds each polynomial
   patch. Each patch equation has degree at most

       K = Σ deg P_i + Σ deg F_j + 2,

   independently of W. Its degree product is at most K^(q+n). The finite
   union therefore has area at most n C_{N+n,m} K^(q+n)+1.
5. The manifold area formula converts the full graph-Jacobian integral to
   graph area, with the scale factor 2^m. Integration of the pointwise bound
   gives a constant

       c(r,ε)⁻¹ · 2^m · (n C_{N+n,m} K^(q+n)+1).

   This depends only on dimensions, ε, and the polynomial degrees, not on W
   or E. `GeometricIntegral.lean` proves the final assembly, including Borel
   measurability of the regular locus and the real-integral conversion.

The graph's defining system in the manuscript is overdetermined, so the
regular-complete-intersection volume lemma cannot simply be applied to all
those equations at once. The finite-patch construction supplies this step.
The printed linear graph-degree estimate is replaced by the proved uniform
degree bound above; no linear dependence on degree is claimed. The graph
uses ambient coordinates R^N × R^n and is scaled to fit the unit-ball lemma.

## Dependencies

All ingredients are proved: the Euclidean area formula, singular-value
interlacing, the regular-level graph-area formula, Bézout, and Crofton.
The files under `MyPaper/External` retain compatibility theorem names for
these results; none of those five declarations is an axiom.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
