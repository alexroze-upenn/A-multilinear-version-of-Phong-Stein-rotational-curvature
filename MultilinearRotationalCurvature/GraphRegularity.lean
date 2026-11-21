/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GraphPolynomials

/-! Full rank of the square-codimension graph patches. -/
noncomputable section
open Module
namespace MultilinearRotationalCurvature

def graphPatchMap {N q n : ℕ} (P : Space N → Space q) (A : Space N → Space n)
    (j : Fin n) (u : Space (N+n)) : Space (q+n) :=
  graphPair (P (graphX N n u)) (spherePatch (A (graphX N n u)) j (graphY N n u))

/-- The graph constraints have full target rank on the correct sphere branch. -/
theorem graphPatchMap_surjective {N q n : ℕ} (P : Space N → Space q)
    (A : Space N → Space n) (j : Fin n) (x : Space N) (y : Space n)
    (hd : DifferentiableAt ℝ (graphPatchMap P A j) (graphPair x y))
    (hP : DifferentiableAt ℝ P x) (hPs : Function.Surjective (fderiv ℝ P x))
    (hy : ‖y‖=1) (ha : A x=‖A x‖ • y) (hj : A x j ≠ 0) :
    Function.Surjective (fderiv ℝ (graphPatchMap P A j) (graphPair x y)) := by
  let R := graphPatchMap P A j
  let D := fderiv ℝ R (graphPair x y)
  let T := spherePatchDerivative (A x) j y
  have hT : Function.Surjective T :=
    T.toLinearMap.surjective_of_injective (spherePatchDerivative_injective (A x) j y hy ha hj)
  have hfirst : (graphX q n).comp D = (fderiv ℝ P x).comp (graphX N n) := by
    have h1 := (graphX q n).hasFDerivAt.comp (graphPair x y) hd.hasFDerivAt
    have hP' : HasFDerivAt P (fderiv ℝ P x) (graphX N n (graphPair x y)) := by simpa using hP.hasFDerivAt
    have h2 := hP'.comp (graphPair x y) (graphX N n).hasFDerivAt
    have h1' : HasFDerivAt (P ∘ graphX N n) ((graphX q n).comp D) (graphPair x y) := by
      simpa [R, Function.comp_def, graphPatchMap] using h1
    exact h1'.unique (by simpa using h2)
  have hright : D.comp (graphInr N n) = (graphInr q n).comp T := by
    have hi : HasFDerivAt (fun z : Space n => graphPair x z) (graphInr N n) y := by
      convert ((graphInr N n).hasFDerivAt.const_add (graphPair x (0 : Space n))) using 1
      funext z
      change graphPair x z = graphPair x 0 + graphPair 0 z
      rw [← graphPair_add]; simp
    have h1 := hd.hasFDerivAt.comp y hi
    have h2 := ((graphInr q n).hasFDerivAt.comp y (hasFDerivAt_spherePatch (A x) j y)).const_add
      (graphPair (P x) (0 : Space n))
    have h1' : HasFDerivAt
        (fun z => graphPair (P x) (spherePatch (A x) j z)) (D.comp (graphInr N n)) y := by
      simpa [Function.comp_def, R, graphPatchMap] using h1
    have h2' : HasFDerivAt
        (fun z => graphPair (P x) (spherePatch (A x) j z)) ((graphInr q n).comp T) y := by
      convert h2 using 1
      funext z
      change graphPair (P x) (spherePatch (A x) j z) = graphPair (P x) 0 + graphPair 0 _
      rw [← graphPair_add]; simp
    exact h1'.unique h2'
  apply block_triangular_surjective D (fderiv ℝ P x) T hPs hT
  · intro ξ
    have h := congrArg (fun L : Space (N+n) →L[ℝ] Space q => L (graphPair ξ 0)) hfirst
    simpa using h
  · intro η
    have h := congrArg (fun L : Space n →L[ℝ] Space (q+n) => graphX q n (L η)) hright
    simpa [graphInr] using h
  · intro η
    have h := congrArg (fun L : Space n →L[ℝ] Space (q+n) => graphY q n (L η)) hright
    simpa [graphInr] using h

end MultilinearRotationalCurvature
