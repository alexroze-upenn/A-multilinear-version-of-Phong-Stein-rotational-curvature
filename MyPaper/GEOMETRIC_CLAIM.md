# Claim inside geometricBound

Update: the former Euclidean area-formula, singular-value interlacing,
and manifold graph-area axioms are now proved from Mathlib. References below
to those external assumptions describe their earlier status. See
`AREA_FORMULA_PROOF.md`, `INTERLACING_PROOF.md`, `MANIFOLD_AREA_PROOF.md`,
and the current `FORMALIZATION.md` axiom list.

`MyPaper.geometricBound_lower_claim`, in `MyPaper/GeometricClaimApplication.lean`,
proves the lower bound

    H^r { W(F(x)+DF_x(Ez))/‖W(F(x)+DF_x(Ez))‖ : ‖z‖<ε }
      ≥ c(r,ε) ∏_{i=1}^r min(1,τ_i),

where E is a linear isometric parametrization of the chosen r-dimensional
subspace and τ_i are the singular values of the actual derivative DG_x∘E.
The measure uses standard Euclidean-normalized Hausdorff measure. The result
is stated in extended nonnegative reals, so an infinite area is not silently
converted to zero. Here r=d−1, and

    ρ = min(ε,1)/(2(r+1)),
    c(r,ε) = (2ρ)^r/(2·2^(r+1)) > 0.

The constant depends only on r and ε, with no dependence on W, F, x, or E.
The proof covers zero singular values and r=0. It does not assume DF or DG
injective. In fact W need not be invertible for this pointwise statement.
The affine-data theorem `geometric_lower_claim_affine` applies to arbitrary
linear differential data, including differentials defined on a tangent space
expressed in an orthonormal basis; no ambient extension is needed for that
formulation. The application theorem uses differentiability of an ambient F,
which covers restrictions of ambient polynomial maps to the variety.

## Domain and correction in the printed proof

The application requires WF(x)≠0, where the manuscript's G=WF/‖WF‖ is defined.
The proposition currently leaves this domain implicit. If the later integral
is intended to include points where WF=0, its meaning there must be specified;
this claim does not supply such a definition or resolve that issue.

The manuscript's assertion that the Jacobian is bounded below by ∏τ_i needs
a dimension-dependent factor. On the small box in the formal proof, the
Jacobian is at least 2^{-(r+1)}∏τ_i. The resulting claimed estimate is unchanged.

## Proof components

* `GeometricClaimGeometry.lean` proves the positive-scaling identity, the exact
  projective change of parameter y=z/(1−⟨v,Az⟩), preservation of the ε-ball in
  the safe halfspace, image inclusion, and rectangular singular coordinates.
* `GeometricClaimBox.lean` proves the volume of a rectangle in orthonormal
  coordinates and that imposing one homogeneous halfspace keeps at least
  half its volume. Reflection and subadditivity prove the latter even when
  the halfspace functional vanishes; no hyperplane-null argument is needed.
* `GeometricClaimRadii.lean` uses radii δ_i=ρ/max(1,τ_i), proving the rectangle
  lies strictly inside the ε-ball and its image under C=P_{v⊥}A lies in the
  unit ball. It proves the product cancellation τ_i/max(1,τ_i)=min(1,τ_i)
  without dividing by potentially zero singular values.
* `GeometricClaimArea.lean` applies the previously proved radial Jacobian and
  general area formula to the controlled half-rectangle. The normal is
  separated from range C by orthogonality. Image inclusion then bounds its
  area by the original Ω.
* `GeometricClaim.lean` assembles the explicit constant and handles deficient
  rank separately: a zero singular value makes the desired product zero.
* `GeometricClaimApplication.lean` proves normalization invariance of Ω,
  differentiates G by the chain rule, and identifies the derivative in the
  bound with the actual DG_x restricted to E.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
