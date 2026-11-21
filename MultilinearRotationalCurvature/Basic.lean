/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Basic linear algebra for Theorem 1.1 of
*A multilinear version of Phong–Stein rotational curvature*.
No results from the manuscript or external papers are assumed here. -/

noncomputable section

namespace MultilinearRotationalCurvature

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The lower coordinates of the image of the bordered matrix with top
row `(0,a)` and bottom row `(b,C)`, restricted to zero top coordinate. -/
def curvatureSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : E →ₗ[ℝ] ℝ) (b : E) (C : E →ₗ[ℝ] E) : Submodule ℝ E :=
  LinearMap.range ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight b) ⊔ a.ker.map C

/-- The manuscript's bordered-matrix definition, expressed without choosing a basis. -/
theorem mem_curvatureSpace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : E →ₗ[ℝ] ℝ) (b : E) (C : E →ₗ[ℝ] E) (z : E) :
    z ∈ curvatureSpace a b C ↔
      ∃ (t : ℝ) (u : E), a u = 0 ∧ t • b + C u = z := by
  simp only [curvatureSpace, Submodule.mem_sup, LinearMap.mem_range,
    Submodule.mem_map, LinearMap.mem_ker, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq]
  constructor
  · rintro ⟨v, ⟨t, rfl⟩, w, ⟨u, hu, rfl⟩, hz⟩
    exact ⟨t, u, hu, hz⟩
  · rintro ⟨t, u, hu, hz⟩
    exact ⟨t • b, ⟨t, rfl⟩, C u, ⟨u, hu, rfl⟩, hz⟩

theorem normal_mem_curvatureSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : E →ₗ[ℝ] ℝ) (b : E) (C : E →ₗ[ℝ] E) :
    b ∈ curvatureSpace a b C := by
  apply (mem_curvatureSpace_iff a b C b).2
  exact ⟨1, 0, by simp, by simp⟩

/-- In particular the exponent `(d+1)/d` is never singular at a regular point. -/
theorem curvatureSpace_finrank_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] ℝ) (b : E) (C : E →ₗ[ℝ] E)
    (hb : b ≠ 0) : 0 < Module.finrank ℝ (curvatureSpace a b C) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨b, normal_mem_curvatureSpace a b C⟩, ?_⟩
  intro h
  apply hb
  exact congrArg Subtype.val h

end MultilinearRotationalCurvature
