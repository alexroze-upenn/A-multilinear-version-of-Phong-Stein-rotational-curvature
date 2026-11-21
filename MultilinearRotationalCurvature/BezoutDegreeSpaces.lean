/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutIndependence
import MultilinearRotationalCurvature.BezoutCounting
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature.Bezout

variable {ι : Type*} [Fintype ι]

def weightedSupport (d : ι → ℕ) (t : ℕ) : Set (ι →₀ ℕ) :=
  {a | ∑ i, d i * a i ≤ t}

abbrev weightedSpace (d : ι → ℕ) (t : ℕ) :=
  MvPolynomial.restrictSupport ℝ (weightedSupport d t)

def weightedSupportEquiv (d : ι → ℕ) (t : ℕ) :
    weightedSupport d t ≃ WeightedExponents ι d t :=
  Finsupp.equivFunOnFinite.subtypeEquiv (fun _ => Iff.rfl)

theorem weightedSpace_finite (d : ι → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    Module.Finite ℝ (weightedSpace d t) := by
  classical
  have : Finite (WeightedExponents ι d t) := weightedExponents_finite d hd t
  letI : Fintype (WeightedExponents ι d t) := Fintype.ofFinite _
  letI : Fintype (weightedSupport d t) := Fintype.ofEquiv _ (weightedSupportEquiv d t).symm
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℝ (weightedSupport d t))

theorem finrank_weightedSpace (d : ι → ℕ) (t : ℕ)
    [Fintype (WeightedExponents ι d t)] :
    Module.finrank ℝ (weightedSpace d t) = Fintype.card (WeightedExponents ι d t) := by
  classical
  letI : Fintype (weightedSupport d t) := Fintype.ofEquiv _ (weightedSupportEquiv d t).symm
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℝ (weightedSupport d t))]
  exact Fintype.card_congr (weightedSupportEquiv d t)

theorem finrank_totalDegree {N : ℕ} (t : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin N) ℝ t) = (t + N).choose N := by
  classical
  have : Finite (WeightedExponents (Fin N) (fun _ => 1) t) :=
    weightedExponents_finite _ (fun _ => by decide) t
  letI : Fintype (WeightedExponents (Fin N) (fun _ => 1) t) := Fintype.ofFinite _
  have he : MvPolynomial.restrictTotalDegree (Fin N) ℝ t = weightedSpace (fun _ => 1) t := by
    unfold MvPolynomial.restrictTotalDegree weightedSpace
    congr 1
    ext a
    simp [weightedSupport, Finsupp.sum_fintype]
  rw [he, finrank_weightedSpace, card_simplex, Fintype.card_fin]

/-- Substituting polynomials of degree `d_i` converts weighted degree at most
`t` into ordinary total degree at most `t`. -/
theorem degree_bind_le {N : ℕ} (P : ι → MvPolynomial (Fin N) ℝ) (t : ℕ)
    (p : weightedSpace (fun i => (P i).totalDegree) t) :
    (MvPolynomial.bind₁ P p.1).totalDegree ≤ t := by
  classical
  have hp := p.2
  change (p.1.support : Set (ι →₀ ℕ)) ⊆ weightedSupport (fun i => (P i).totalDegree) t at hp
  conv_lhs => rw [p.1.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  rw [MvPolynomial.bind₁_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    ∑ i ∈ a.support, (P i ^ a i).totalDegree ≤ ∑ i ∈ a.support, (P i).totalDegree * a i :=
      Finset.sum_le_sum (fun i _ => by simpa only [mul_comm] using MvPolynomial.totalDegree_pow (P i) (a i))
    _ = ∑ i, (P i).totalDegree * a i := by
      exact Finsupp.sum_fintype a (fun i n => (P i).totalDegree * n) (by simp)
    _ ≤ t := hp ha

/-- Independent interpolation families yield the bounded-degree dimension
inequality needed for the sharp Bézout bound. -/
theorem weighted_dimension_inequality {N k : ℕ}
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (hd : ∀ i, 0 < (P i).totalDegree)
    (x : Fin k → Space N) (hx : ∀ j, polynomialSystem P (x j) = 0)
    (hr : ∀ j, Function.Surjective (fderiv ℝ (polynomialSystem P) (x j)))
    (g : Fin k → MvPolynomial (Fin N) ℝ)
    (hg : ∀ j i, MvPolynomial.eval (fun a => x j a) (g i) = if j = i then 1 else 0) :
    ∃ L : ℕ, ∀ t : ℕ,
      letI : Fintype (WeightedExponents ι (fun i => (P i).totalDegree) t) :=
        @Fintype.ofFinite _ (weightedExponents_finite _ hd t)
      k * Fintype.card (WeightedExponents ι (fun i => (P i).totalDegree) t) ≤
        (t + L + N).choose N := by
  classical
  let L := Finset.univ.sup (fun i => (g i).totalDegree)
  refine ⟨L, ?_⟩
  intro t
  letI : Fintype (WeightedExponents ι (fun i => (P i).totalDegree) t) :=
    @Fintype.ofFinite _ (weightedExponents_finite _ hd t)
  have : Module.Finite ℝ (weightedSpace (fun i => (P i).totalDegree) t) :=
    weightedSpace_finite _ hd t
  let A : (Fin k → weightedSpace (fun i => (P i).totalDegree) t) →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin N) ℝ (t + L) :=
    { toFun := fun h => ⟨∑ i, g i * MvPolynomial.bind₁ P (h i).1, by
        apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        apply MvPolynomial.totalDegree_finsetSum_le
        intro i _
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have hi : (g i).totalDegree ≤ L := by
            exact Finset.le_sup (f := fun i => (g i).totalDegree) (Finset.mem_univ i)
          have hj := degree_bind_le P t (h i)
          omega)⟩
      map_add' := by intro a b; apply Subtype.ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c a; apply Subtype.ext; simp [Finset.smul_sum] }
  have hi : Function.Injective A := by
    intro a b hab
    have hz := congrArg (fun z => z.1) (show A (a - b) = 0 by rw [map_sub, hab, sub_self])
    have he := relation_zero_of_interpolation hι P x hx hr g hg
      (fun i => ((a - b) i).1) hz
    funext i
    apply Subtype.ext
    exact sub_eq_zero.mp (he i)
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi_fintype, finrank_weightedSpace, finrank_totalDegree] using hb

end MultilinearRotationalCurvature.Bezout
