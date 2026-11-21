/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDefinitions
import MultilinearRotationalCurvature.Wiggle
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The tangent directions chosen in the final proof in the manuscript. -/
noncomputable section
open Module
open scoped BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature

/-- Remove from the tangent space exactly the directions whose mixed image
is radial, then take its orthogonal complement. -/
theorem exists_curvature_frame {n : ℕ} (a : Space n →ₗ[ℝ] ℝ)
    (b : Space n) (C : Space n →ₗ[ℝ] Space n) (hb : b ≠ 0) :
    ∃ (r : ℕ) (U : Space r →ₗᵢ[ℝ] Space n),
      (∀ z, U z ∈ a.ker) ∧ Function.Injective (C.comp U.toLinearMap) ∧
      b ∉ (C.comp U.toLinearMap).range ∧
      curvatureSpace a b C = Submodule.span ℝ {b} ⊔ (C.comp U.toLinearMap).range ∧
      finrank ℝ (curvatureSpace a b C) = r + 1 := by
  let T : a.ker →ₗ[ℝ] Space n := C.comp a.ker.subtype
  let K : Submodule ℝ a.ker := (Submodule.span ℝ {b}).comap T
  let e := (stdOrthonormalBasis ℝ Kᗮ).repr.symm
  let U : Space (finrank ℝ Kᗮ) →ₗᵢ[ℝ] Space n :=
    a.ker.subtypeₗᵢ.comp (Kᗮ.subtypeₗᵢ.comp e.toLinearIsometry)
  have hU (z) : U z ∈ a.ker := (Kᗮ.subtypeₗᵢ (e z)).property
  have hUK (z) : (⟨U z, hU z⟩ : a.ker) ∈ Kᗮ := (e z).property
  have hzero (z) (hz : C (U z) ∈ Submodule.span ℝ {b}) : z = 0 := by
    have hk : (⟨U z, hU z⟩ : a.ker) ∈ K := hz
    have he : (⟨U z, hU z⟩ : a.ker) = 0 :=
      (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hk (hUK z)
    apply U.injective
    simpa using congrArg Subtype.val he
  have hB : Function.Injective (C.comp U.toLinearMap) := by
    intro z w h
    change C (U z) = C (U w) at h
    apply sub_eq_zero.mp
    apply hzero (z - w)
    have hz : C (U (z - w)) = 0 := by
      simp only [map_sub, h, sub_self]
    rw [hz]
    exact Submodule.zero_mem _
  have hrad : b ∉ (C.comp U.toLinearMap).range := by
    rintro ⟨z, hz⟩
    have hzb : C (U z) ∈ Submodule.span ℝ {b} := by
      change (C.comp U.toLinearMap) z ∈ Submodule.span ℝ {b}
      rw [hz]
      exact Submodule.mem_span_singleton_self b
    have hz0 := hzero z hzb
    subst z
    exact hb (by simpa using hz.symm)
  have hrange : (C.comp U.toLinearMap).range = Kᗮ.map T := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨U z, hU z⟩, hUK z, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := e.surjective ⟨z, hz⟩
      refine ⟨w, ?_⟩
      exact congrArg (fun v : Kᗮ => T v) hw
  have hTK : K.map T ≤ Submodule.span ℝ {b} := by
    rintro v ⟨z, hz, rfl⟩
    exact hz
  have hsum : Submodule.span ℝ {b} ⊔ T.range =
      Submodule.span ℝ {b} ⊔ (C.comp U.toLinearMap).range := by
    rw [hrange, ← Submodule.map_top T, ← K.isCompl_orthogonal.sup_eq_top,
      Submodule.map_sup]
    rw [← sup_assoc, sup_eq_left.mpr hTK]
  have hcurv : curvatureSpace a b C =
      Submodule.span ℝ {b} ⊔ (C.comp U.toLinearMap).range := by
    rw [← hsum]
    change LinearMap.range ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight b) ⊔ a.ker.map C =
      Submodule.span ℝ {b} ⊔ T.range
    congr 1
    · ext v
      simp [LinearMap.mem_range, Submodule.mem_span_singleton]
    · ext v
      constructor
      · rintro ⟨u, hu, hCu⟩
        exact ⟨⟨u, hu⟩, hCu⟩
      · rintro ⟨u, hCu⟩
        exact ⟨u, u.property, hCu⟩
  refine ⟨finrank ℝ Kᗮ, U, hU, hB, hrad, hcurv, ?_⟩
  rw [hcurv, sup_comm, Submodule.finrank_sup_span_singleton hrad,
    LinearMap.finrank_range_of_inj hB, finrank_euclideanSpace_fin]

end MultilinearRotationalCurvature
