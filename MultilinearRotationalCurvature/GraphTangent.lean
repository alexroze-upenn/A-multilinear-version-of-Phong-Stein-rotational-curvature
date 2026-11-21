/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.RegularLevelDefs
import MultilinearRotationalCurvature.GraphJacobian
import MultilinearRotationalCurvature.GraphPatchVolume

/-! Tangent-space graph Jacobians. -/
noncomputable section
open Module
namespace MultilinearRotationalCurvature

def graphTangentJacobian {N q n : ℕ} (P : Space N → Space q)
    (G : Space N → Space n) (x : Space N) : ℝ :=
  (graphLinear (regularTangent P x).subtypeₗᵢ
    ((fderiv ℝ G x).comp (regularTangent P x).subtypeL)).normDet

def scaledGraph {N n : ℕ} (G : Space N → Space n) (x : Space N) : Space (N+n) :=
  (1/2:ℝ) • graphPair x (G x)

/-- An orthonormal parametrization of a subspace of the tangent space. -/
def tangentFrame {N q r : ℕ} (P : Space N → Space q) (x : Space N)
    (E : Space r →ₗᵢ[ℝ] Space N) (hE : ∀ z, E z ∈ regularTangent P x) :
    Space r →ₗᵢ[ℝ] regularTangent P x where
  toLinearMap := E.toLinearMap.codRestrict _ hE
  norm_map' z := E.norm_map z

theorem tangent_truncated_product_le_graph {N q n r : ℕ}
    (P : Space N → Space q) (G : Space N → Space n) (x : Space N)
    (E : Space r →ₗᵢ[ℝ] Space N) (hE : ∀ z, E z ∈ regularTangent P x) :
    (∏ i : Fin r, max 1 (((fderiv ℝ G x).comp E.toContinuousLinearMap).toLinearMap.singularValues i.val)) ≤
      graphTangentJacobian P G x := by
  exact restricted_singular_product_le_graph (regularTangent P x).subtypeₗᵢ
    ((fderiv ℝ G x).comp (regularTangent P x).subtypeL) (tangentFrame P x E hE)

end MultilinearRotationalCurvature
