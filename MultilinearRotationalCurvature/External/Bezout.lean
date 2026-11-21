/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutGrowth

/-!
# Affine Bézout, nonsingular real specialization (proved compatibility interface)

Pinaki Mondal, *How many zeroes? Counting solutions of systems of polynomials
via toric geometry at infinity*, AMS, 2021, Theorem I.2 (affine Bézout), p. 2.
Author's text: https://pinakimondal.org/wp-content/uploads/2021/12/p1_to_16.pdf

The former axiom is now proved directly over the reals, by interpolation,
local inverse branches, and weighted polynomial degree growth. No complex
Bézout theorem or generic coordinate-ring bound is assumed. The reference
above records the original mathematical provenance of this interface.
The proof permits positive-dimensional components of the zero set. It also
handles constant equations and the empty zero-dimensional system, without
adding positive-degree or finiteness hypotheses.
-/
noncomputable section
namespace MultilinearRotationalCurvature.External

theorem bezout_nonsingular_real {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ) :
    ({x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) :=
  MultilinearRotationalCurvature.Bezout.bezout_nonsingular_real hι P

end MultilinearRotationalCurvature.External
