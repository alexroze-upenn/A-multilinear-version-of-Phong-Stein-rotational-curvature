/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Wiggle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The flag-exponent part of BLInequalityLemma. These theorems do not
assume the lemma or its analytic sublevel estimate. -/
noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature

/-- The dimension condition makes each weighted flag coefficient nonpositive. -/
theorem flagCoefficient_nonpos {ι : Type*} [Fintype ι]
    (p d c : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (a n : ℝ) (hscale : ∑ k, p k * d k = n)
    (hdim : (∑ k, if active k then p k * (d k - c k) else 0) ≤ a * n) :
    (∑ k, p k * (-a * d k + if active k then d k - c k else 0)) ≤ 0 := by
  have heq : (∑ k, p k * (-a * d k + if active k then d k - c k else 0)) =
      -a * (∑ k, p k * d k) +
        ∑ k, if active k then p k * (d k - c k) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [heq, hscale]
  linarith

/-- Replacing a cutoff i_k by the larger cutoff τ_k bounds the coefficient
of every nonnegative singular-value gap. -/
theorem cutoffCoefficient_le (d c a : ℝ) (selected active : Prop)
    [Decidable selected] [Decidable active] (hsel : selected → active) (hc : c ≤ d) :
    (if selected then d - c - a * d else -a * d) ≤
      -a * d + if active then d - c else 0 := by
  by_cases hs : selected
  · rw [ite_eq_left hs, ite_eq_left (hsel hs)]
    linarith
  · rw [ite_eq_right hs]
    split_ifs <;> linarith

/-- Summing over nonnegative singular-value gaps preserves the sign. -/
theorem weighted_flagExponent_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (R upper : ι → κ → ℝ) (γ : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hγ : ∀ j, 0 ≤ γ j)
    (hR : ∀ k j, R k j ≤ upper k j)
    (hupper : ∀ j, (∑ k, p k * upper k j) ≤ 0) :
    (∑ k, p k * ∑ j, R k j * γ j) ≤ 0 := by
  have heq : (∑ k, p k * ∑ j, R k j * γ j) =
      ∑ j, (∑ k, p k * R k j) * γ j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonpos_of_nonneg _ (hγ j)
  exact (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hR k j) (hp k))).trans
    (hupper j)

/-- Controls the real powers of sums of exponentials without pretending that
noninteger powers expand as finite sums. -/
theorem exp_sum_rpow_product_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → κ → ℝ) (M p : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hR : ∀ k j, R k j ≤ M k)
    (hM : (∑ k, p k * M k) ≤ 0) :
    (∏ k, (∑ j, Real.exp (R k j)) ^ p k) ≤
      ∏ k, (Fintype.card κ : ℝ) ^ p k := by
  have hpoint (k : ι) : (∑ j, Real.exp (R k j)) ^ p k ≤
      (Fintype.card κ : ℝ) ^ p k * Real.exp (M k * p k) := by
    have hs : (∑ j, Real.exp (R k j)) ≤ (Fintype.card κ : ℝ) * Real.exp (M k) := by
      calc
        _ ≤ ∑ _j : κ, Real.exp (M k) :=
          Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr (hR k j))
        _ = _ := by simp
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) hs (hp k)
    simpa only [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le,
      ← Real.exp_mul] using hpow
  have hprod := Finset.prod_le_prod₀
    (fun k (_ : k ∈ Finset.univ) => Real.rpow_nonneg
      (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (p k))
    (fun k (_ : k ∈ Finset.univ) => hpoint k)
  have hexp : (∏ k, Real.exp (M k * p k)) ≤ 1 := by
    rw [← Real.exp_sum]
    apply Real.exp_le_one_iff.mpr
    simpa only [mul_comm] using hM
  calc
    _ ≤ ∏ k, (Fintype.card κ : ℝ) ^ p k * Real.exp (M k * p k) := hprod
    _ = (∏ k, (Fintype.card κ : ℝ) ^ p k) * ∏ k, Real.exp (M k * p k) :=
      Finset.prod_mul_distrib
    _ ≤ (∏ k, (Fintype.card κ : ℝ) ^ p k) * 1 :=
      mul_le_mul_of_nonneg_left hexp
        (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) (p k))
    _ = _ := mul_one _

/-- Complete discrete flag argument used at the end of BLInequalityLemma.
The active and selected predicates encode j ≤ τ_k and j ≤ i_k respectively.
All constants are independent of the singular-value gaps γ. -/
theorem discreteBLBound {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    (p d : ι → ℝ) (c : ι → J → ℝ) (a γ : J → ℝ) (n : ℝ)
    (active : ι → J → Prop) (selected : ι → κ → J → Prop)
    [∀ k, DecidablePred (active k)] [∀ k i, DecidablePred (selected k i)]
    (hp : ∀ k, 0 ≤ p k) (hγ : ∀ j, 0 ≤ γ j)
    (hc : ∀ k j, c k j ≤ d k)
    (hsel : ∀ k i j, selected k i j → active k j)
    (hscale : ∑ k, p k * d k = n)
    (hdim : ∀ j, (∑ k, if active k j then p k * (d k - c k j) else 0) ≤ a j * n) :
    (∏ k, (∑ i, Real.exp (∑ j,
      (if selected k i j then d k - c k j - a j * d k else -a j * d k) * γ j)) ^ p k) ≤
        ∏ k, (Fintype.card κ : ℝ) ^ p k := by
  let upper : ι → J → ℝ := fun k j =>
    -a j * d k + if active k j then d k - c k j else 0
  let M : ι → ℝ := fun k => ∑ j, upper k j * γ j
  have hupper (j : J) : (∑ k, p k * upper k j) ≤ 0 :=
    flagCoefficient_nonpos p d (fun k => c k j) (fun k => active k j)
      (a j) n hscale (hdim j)
  have hM : (∑ k, p k * M k) ≤ 0 :=
    weighted_flagExponent_nonpos p upper upper γ hp hγ (fun _ _ => le_rfl) hupper
  apply exp_sum_rpow_product_le _ M p hp _ hM
  intro k i
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right
    (cutoffCoefficient_le (d k) (c k j) (a j) (selected k i j) (active k j)
      (hsel k i j) (hc k j)) (hγ j)

end MultilinearRotationalCurvature
