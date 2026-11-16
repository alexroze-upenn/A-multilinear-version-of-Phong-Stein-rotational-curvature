# Bézout status: complete

The original nonsingular real Bézout statement is now proved in
`MyPaper/BezoutGrowth.lean`. `MyPaper/External/Bezout.lean` is a theorem wrapper,
not an axiom. See `BEZOUT_PROOF.md` for the proof and `MyPaper/BezoutAudit.lean`
for the statements and independent axiom audit.

The earlier generic-coordinate-ring approach was superseded by a direct
interpolation and weighted-degree-growth argument. Its conditional reductions
remain in `BezoutReduction.lean`, but the full proof does not use them or assume
`GenericCoordinateRingBound`.
