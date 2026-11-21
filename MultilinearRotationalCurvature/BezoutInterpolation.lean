/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Set.Card

/-! Finite interpolation and a coordinate-ring dimension bound for distinct
common zeros. No Bézout theorem is imported or assumed here. -/
noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature.Bezout

variable {K σ τ : Type*} [Field K] [Fintype τ]

/-- Joint evaluation at a finite family of points. -/
def evaluation (x : τ → σ → K) : MvPolynomial σ K →ₐ[K] (τ → K) :=
  AlgHom.pi (fun i => MvPolynomial.aeval (x i))

omit [Fintype τ] in
@[simp] theorem evaluation_apply (x : τ → σ → K) (p : MvPolynomial σ K) (i : τ) :
    evaluation x p i = MvPolynomial.eval (x i) p := rfl

/-- Multivariate Lagrange interpolation: distinct points can be assigned
arbitrary scalar values by a polynomial. No assumption on the field's size. -/
theorem evaluation_surjective (x : τ → σ → K) (hx : Function.Injective x) :
    Function.Surjective (evaluation x) := by
  classical
  have hcoord : ∀ i j : τ, i ≠ j → ∃ k, x i k ≠ x j k := by
    intro i j hij
    by_contra h
    push Not at h
    exact hij (hx (funext h))
  let k (i j : τ) (h : i ≠ j) : σ := Classical.choose (hcoord i j h)
  have hk (i j : τ) (h : i ≠ j) : x i (k i j h) ≠ x j (k i j h) :=
    Classical.choose_spec (hcoord i j h)
  let factor (i j : τ) : MvPolynomial σ K :=
    if h : i = j then 1 else
      MvPolynomial.C ((x i (k i j h) - x j (k i j h))⁻¹) *
        (MvPolynomial.X (k i j h) - MvPolynomial.C (x j (k i j h)))
  have hf_self (i j : τ) : MvPolynomial.eval (x i) (factor i j) = 1 := by
    dsimp [factor]
    split_ifs with h
    · simp
    · simp [sub_ne_zero.mpr (hk i j h)]
  have hf_other (i j : τ) (h : i ≠ j) :
      MvPolynomial.eval (x j) (factor i j) = 0 := by
    simp [factor, h]
  let basis (i : τ) : MvPolynomial σ K := ∏ j, factor i j
  have hb (i j : τ) : MvPolynomial.eval (x j) (basis i) = if i = j then 1 else 0 := by
    dsimp [basis]
    rw [map_prod]
    split_ifs with h
    · subst j
      exact Finset.prod_eq_one (fun j _ => hf_self i j)
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (hf_other i j h)
  intro values
  refine ⟨∑ i, MvPolynomial.C (values i) * basis i, ?_⟩
  ext j
  simp [evaluation_apply, map_sum, map_mul, hb]

/-- Distinct common zeros give linearly independent evaluation functionals:
their number is bounded by the dimension of a finite coordinate ring.
This is only the counting reduction, not the product-of-degrees estimate. -/
theorem card_le_finrank_quotient (x : τ → σ → K) (hx : Function.Injective x)
    (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)]
    (hI : ∀ p ∈ I, ∀ i, MvPolynomial.eval (x i) p = 0) :
    Fintype.card τ ≤ Module.finrank K (MvPolynomial σ K ⧸ I) := by
  let f := Ideal.Quotient.liftₐ I (evaluation x) (fun p hp => funext (hI p hp))
  have hf : Function.Surjective f := by
    intro values
    obtain ⟨p, hp⟩ := evaluation_surjective x hx values
    refine ⟨Ideal.Quotient.mk I p, ?_⟩
    exact hp
  have hd := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hf
  simpa using hd

/-- A finite-dimensional coordinate ring bounds *all* its rational points.
Finiteness of the zero set is a conclusion, not an extra premise. -/
theorem encard_zeroSet_le_finrank (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    ({x : σ → K | ∀ p ∈ I, MvPolynomial.eval x p = 0}).encard ≤
      (Module.finrank K (MvPolynomial σ K ⧸ I) : ℕ∞) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨x, hx, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ n).mp hn
  have hd := card_le_finrank_quotient x hinj I (fun p hp i => hx i p hp)
  exact_mod_cast (show n ≤ Module.finrank K (MvPolynomial σ K ⧸ I) from by simpa using hd)

end MultilinearRotationalCurvature.Bezout
