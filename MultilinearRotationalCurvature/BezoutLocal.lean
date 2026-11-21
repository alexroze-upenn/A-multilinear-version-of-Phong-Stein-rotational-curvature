/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Nonsingular real zeros of a square polynomial system are isolated.
This does not assert finiteness or the Bézout degree bound. -/
noncomputable section
namespace MultilinearRotationalCurvature.Bezout

theorem exists_local_chart {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (x : Space N)
    (hr : Function.Surjective (fderiv ℝ (polynomialSystem P) x)) :
    ∃ chart : OpenPartialHomeomorph (Space N) (EuclideanSpace ℝ ι),
      (chart : Space N → EuclideanSpace ℝ ι) = polynomialSystem P ∧ x ∈ chart.source := by
  let L := fderiv ℝ (polynomialSystem P) x
  have hdim : Module.finrank ℝ (Space N) = Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    simp [hι]
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hr
  let e : Space N ≃L[ℝ] EuclideanSpace ℝ ι :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hr)
  have hd : HasStrictFDerivAt (polynomialSystem P) (e : Space N →L[ℝ] _) x := by
    simpa [e, ContinuousLinearEquiv.coe_ofBijective] using
      (system_contDiff P).contDiffAt.hasStrictFDerivAt (by norm_num)
  let chart := hd.toOpenPartialHomeomorph (polynomialSystem P)
  exact ⟨chart, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

theorem exists_isolating_neighborhood {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (x : Space N) (hx : polynomialSystem P x = 0)
    (hr : Function.Surjective (fderiv ℝ (polynomialSystem P) x)) :
    ∃ U : Set (Space N), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, polynomialSystem P y = 0 ↔ y = x := by
  obtain ⟨chart, hchart, hmem⟩ := exists_local_chart hι P x hr
  refine ⟨chart.source, chart.open_source, hmem, ?_⟩
  intro y hy
  constructor
  · intro hz
    exact chart.injOn hy hmem (by rw [hchart]; exact hz.trans hx.symm)
  · rintro rfl
    exact hx

/-- Each nonsingular solution persists when the right-hand side is perturbed,
inside any prescribed open neighborhood of that solution. -/
theorem exists_target_neighborhood {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (x : Space N) (hr : Function.Surjective (fderiv ℝ (polynomialSystem P) x))
    (U : Set (Space N)) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set (EuclideanSpace ℝ ι), IsOpen V ∧ polynomialSystem P x ∈ V ∧
      ∀ y ∈ V, ∃ z ∈ U, polynomialSystem P z = y := by
  obtain ⟨chart, hchart, hmem⟩ := exists_local_chart hι P x hr
  refine ⟨chart '' (chart.source ∩ U), chart.isOpen_image_source_inter hU, ?_, ?_⟩
  · exact ⟨x, ⟨hmem, hx⟩, congrFun hchart x⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, (congrFun hchart z).symm⟩

end MultilinearRotationalCurvature.Bezout
