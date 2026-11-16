# First lemma of the algebraic-variety subsection

The source is `paper.tex`, lines 330–342. The author confirmed that
`deg P` means the **product of the total degrees of the component polynomials**.
It does not mean their maximum degree. The ambient `ℝ^n` in the definition of
V is read as `ℝ^N`, consistently with the domain of P. In the proof's final
display, replacing the intersection count by its Bézout upper bound gives
an inequality, not the printed equality.

`MyPaper.algebraic_volume_bound` in `MyPaper/AlgebraicVolume.lean` states

    ∃ C > 0, ∀ P : Fin (N-m) → MvPolynomial (Fin N) ℝ,
      Hᵐ (regularZeroSet (polynomialSystem P) ∩ ball 0 1)
        ≤ ENNReal.ofReal (C * degreeProduct P).

Here `m ≤ N`, the constant is chosen BEFORE P, and Hᵐ is standard
Euclidean-normalized Hausdorff measure. The derivative's surjectivity in
`regularZeroSet` is exactly the manuscript's rank condition, as proved in
`regularZeroSet_eq_rank`. Constant component polynomials and both endpoint
dimensions m=0 and m=N are allowed; no extra regularity, degree-positivity,
compactness, or global complete-intersection assumption is imposed.

The proof represents each affine slice by Lx=t, constructs polynomial
representatives of its scalar equations, proves that each has degree at most
one, and proves that adjoining them cannot increase the degree product.
The combined system has N equations in N variables. Each transverse
intersection is a nonsingular zero of that square system, so Bézout bounds
its count. Crofton integrates the bound against a probability measure on
slice parameters; its normalization is absorbed into the dimension constant.
This avoids asserting that EVERY affine intersection is finite.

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
