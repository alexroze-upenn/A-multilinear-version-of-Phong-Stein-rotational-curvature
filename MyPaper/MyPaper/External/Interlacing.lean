/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MyPaper.SingularInterlacing

/-!
# Proved singular-value interlacing (compatibility interface)

The former external Cauchy-interlacing axiom is now a theorem proved by
`MyPaper.singularValues_isometric_restriction_le`. Its original statement
is preserved, including arbitrary finite-dimensional real source spaces
and all natural-number indices of the zero-padded singular-value sequence.

The proof uses Mathlib's spectral theorem and a dimension argument. It
assumes no interlacing or min-max theorem and no external mathematical result.
See `INTERLACING_PROOF.md` and `MyPaper/InterlacingAudit.lean`.
-/
noncomputable section
namespace MyPaper.External
theorem singularValues_isometric_restriction_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r n : ℕ} (T : E →L[ℝ] Space n) (I : Space r →ₗᵢ[ℝ] E) (i : ℕ) :
    (T.comp I.toContinuousLinearMap).toLinearMap.singularValues i ≤
      T.toLinearMap.singularValues i := by
  exact MyPaper.singularValues_isometric_restriction_le T I i
end MyPaper.External
