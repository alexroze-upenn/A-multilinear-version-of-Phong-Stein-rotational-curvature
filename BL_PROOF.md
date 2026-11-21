# Wiggle room and the BL inequality

`MultilinearRotationalCurvature.wiggleRoomProposition` (`MultilinearRotationalCurvature/Wiggle.lean`) proves the
near-affine-plane proposition using compactness of bounded orthogonal
projections and stability of rank. `MultilinearRotationalCurvature.blInequalityLemma`
(`MultilinearRotationalCurvature/BLFinal.lean`) proves the BL inequality, including
dimension zero. Both use only the standard logical axioms.

The proof proceeds through these components:

1. `BLSublevel.lean` and `BLRows.lean`: independent-row affine sublevel
   bounds and automatic flag-adapted row selection.
2. `BLLayercake.lean`: inverse-power layer cake and flag-tail integration.
3. `BLSpectral.lean`: singular coordinates, determinant normalization,
   and orthogonal invariance of the kernel.
4. `BLCutoffs.lean` and `BLUniform.lean`: admissibility cutoffs and
   separation, uniform in the local parameters.
5. `BLGaps.lean` and `BLCompact.lean`: the singular-gap product estimate
   and one bound over the compact parameter set and every frame.
6. `BLFinal.lean` and `BLLocal.lean`: final assembly and local uniformity.

`SurfaceJacobian.lean` and `SurfaceArea.lean` prove the related surface-area
identity. Its Euclidean area formula is proved in
`AreaFormulaAssembly.lean`; it is no longer an external assumption.

The definition of Q uses all exterior-product vectors
`Wv, WB e_1, ..., WB e_r`. Omega is the measure of the normalized
`W(v+Bh)` image. The main theorem derives the rank and nonvanishing
conditions required by these estimates from its own hypotheses.

The [archived detailed development](docs/archive/BL_PROOF.md) contains the
longer intermediate arguments. Its statements about unfinished results or
external area-formula assumptions describe earlier stages only.

## Verification

Run `./scripts/verify.sh` from this project directory after
`lake exe cache get`. The default `lake build` compiles the proofs and
`Verification.lean`, whose enforced axiom policy rejects `sorryAx` and all
unapproved axioms. The script also runs all seven detailed axiom audits.
This result uses only `propext`, `Classical.choice`, and `Quot.sound`.
The final `localTheorem` additionally uses the explicitly adopted Gressman
criterion; see [FORMALIZATION.md](FORMALIZATION.md).
