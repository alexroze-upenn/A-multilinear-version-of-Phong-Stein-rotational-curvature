/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutInterpolation
import MultilinearRotationalCurvature.BezoutDeformation

/-! Historical coordinate-ring approach to Bézout. These conditional reductions
remain available, but the full theorem is now proved independently in
`BezoutGrowth.lean`. The generic coordinate-ring estimate is not used there. -/
noncomputable section
namespace MultilinearRotationalCurvature.Bezout

/-- The ideal defining a fiber of the polynomial map. -/
def fiberIdeal {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) (y : EuclideanSpace ℝ ι) :
    Ideal (MvPolynomial (Fin N) ℝ) :=
  Ideal.span (Set.range (fun i => P i - MvPolynomial.C (y i)))

/-- A finite-dimensional fiber coordinate ring bounds the cardinality of
that fiber, expressed in the Euclidean coordinates of the paper. -/
theorem fiber_encard_le_finrank {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) (y : EuclideanSpace ℝ ι)
    [Module.Finite ℝ (MvPolynomial (Fin N) ℝ ⧸ fiberIdeal P y)] :
    ({x : Space N | polynomialSystem P x = y}).encard ≤
      (Module.finrank ℝ (MvPolynomial (Fin N) ℝ ⧸ fiberIdeal P y) : ℕ∞) := by
  let coords : Space N → (Fin N → ℝ) := fun x j => x j
  have hinj : Function.Injective coords := by
    intro a b h
    ext j
    exact congrFun h j
  have hs : coords '' {x : Space N | polynomialSystem P x = y} ⊆
      {a : Fin N → ℝ | ∀ p ∈ fiberIdeal P y, MvPolynomial.eval a p = 0} := by
    rintro _ ⟨x, hx, rfl⟩ p hp
    have hker : fiberIdeal P y ≤ RingHom.ker (MvPolynomial.eval (coords x)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change MvPolynomial.eval (coords x) (P i - MvPolynomial.C (y i)) = 0
      have hi := congrArg (fun v : EuclideanSpace ℝ ι => v i) hx
      change MvPolynomial.eval (coords x) (P i) = y i at hi
      simp [map_sub, hi]
    exact hker hp
  calc
    _ = (coords '' {x : Space N | polynomialSystem P x = y}).encard :=
      (hinj.encard_image _).symm
    _ ≤ _ := Set.encard_mono hs
    _ ≤ _ := encard_zeroSet_le_finrank (fiberIdeal P y)

/-- Precise unproved algebraic target: on a dense set of right-hand sides,
the fiber coordinate rings are finite and their dimensions are bounded by the
product of the original component degrees. This is a definition of a proposition,
not an axiom or an asserted theorem. -/
def GenericCoordinateRingBound {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ S : Set (EuclideanSpace ℝ ι), Dense S ∧ ∀ y ∈ S,
    Module.Finite ℝ (MvPolynomial (Fin N) ℝ ⧸ fiberIdeal P y) ∧
      Module.finrank ℝ (MvPolynomial (Fin N) ℝ ⧸ fiberIdeal P y) ≤ degreeProduct P

/-- Once the generic coordinate-ring estimate is proved, the original
nonsingular Bézout statement follows with no finiteness assumption on its
zero fiber. The additional hypothesis is displayed and remains unproved. -/
theorem nonsingular_bound_of_generic_coordinate_ring_bound {N : ℕ}
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = N)
    (P : ι → MvPolynomial (Fin N) ℝ) (hgeneric : GenericCoordinateRingBound P) :
    ({x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) := by
  obtain ⟨S, hS, hbound⟩ := hgeneric
  apply nonsingular_bound_of_dense_fiber_bound hι P (degreeProduct P) S hS
  intro y hy
  obtain ⟨hfinite, hdegree⟩ := hbound y hy
  have : Module.Finite ℝ (MvPolynomial (Fin N) ℝ ⧸ fiberIdeal P y) := hfinite
  exact (fiber_encard_le_finrank P y).trans (by exact_mod_cast hdegree)

end MultilinearRotationalCurvature.Bezout
