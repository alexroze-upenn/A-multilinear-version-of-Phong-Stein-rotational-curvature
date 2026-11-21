/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AlgebraicVarietyDefs
import MultilinearRotationalCurvature.AreaFormulaWeighted

/-! Pure regular-level tangent definitions, independent of algebraic volume bounds. -/
noncomputable section
open Module
namespace MultilinearRotationalCurvature
def regularTangent {N q : ℕ} (P : Space N → Space q) (x : Space N) : Submodule ℝ (Space N) :=
  (fderiv ℝ P x).ker

namespace ManifoldGraph
variable {N q m : ℕ}
theorem tangent_dimension (hdim : q+m=N) (P : Space N → Space q) (x : Space N)
    (hx : x ∈ regularZeroSet P) : finrank ℝ (regularTangent P x) = m := by
  have hr := (fderiv ℝ P x).toLinearMap.finrank_range_add_finrank_ker
  have he : (fderiv ℝ P x).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hx.2
  rw [he,finrank_top,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at hr
  change finrank ℝ (fderiv ℝ P x).toLinearMap.ker = m
  omega

end ManifoldGraph
end MultilinearRotationalCurvature
