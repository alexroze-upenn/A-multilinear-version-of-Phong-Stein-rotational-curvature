/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutDegreeSpaces
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

noncomputable section
open scoped BigOperators Topology
open Filter
namespace MultilinearRotationalCurvature.Bezout

/-- Comparing the leading growth of degree simplices cancels all factorials
and additive degree shifts. -/
theorem bound_of_simplex_growth (k D L N : ℕ)
    (h : ∀ t : ℕ, k * (t + N).choose N ≤ D * (t + L + N).choose N) : k ≤ D := by
  let R (c t : ℕ) : ℝ := ∏ i ∈ Finset.range N, (1 + ((c : ℝ) + i) / ((t : ℝ) + 1))
  have hlim (c : ℕ) : Tendsto (R c) atTop (𝓝 1) := by
    have hi (i : ℕ) : Tendsto
        (fun t : ℕ => 1 + ((c : ℝ) + i) / ((t : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        (tendsto_const_nhds.mul
          (show Tendsto (fun t : ℕ => ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) by
            simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
    simpa [R] using tendsto_finsetProd (Finset.range N) (fun i _ => hi i)
  have hformula (t c : ℕ) :
      (N.factorial : ℝ) * ((t + c + N).choose N : ℝ) = ((t : ℝ) + 1) ^ N * R c t := by
    have hp := congrArg (fun a : ℕ => (a : ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose (t + c) N)
    rw [Nat.ascFactorial_eq_prod_range] at hp
    push_cast at hp
    rw [← hp]
    have hf : ∀ i : ℕ, (t : ℝ) + c + 1 + i =
        ((t : ℝ) + 1) * (1 + ((c : ℝ) + i) / ((t : ℝ) + 1)) := by
      intro i
      have ht : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      <;> ring
    simp_rw [hf]
    rw [Finset.prod_mul_distrib]
    simp [R]
  have hh (t : ℕ) : (k : ℝ) * R 0 t ≤ (D : ℝ) * R L t := by
    have ht : 0 < ((t : ℝ) + 1) ^ N := by positivity
    have hc : (k : ℝ) * (N.factorial * ((t + N).choose N : ℝ)) ≤
        (D : ℝ) * (N.factorial * ((t + L + N).choose N : ℝ)) := by
      have hc' : (k : ℝ) * ((t + N).choose N : ℝ) ≤
          (D : ℝ) * ((t + L + N).choose N : ℝ) := by exact_mod_cast h t
      nlinarith [show (0 : ℝ) ≤ N.factorial by positivity]
    have hf0 := hformula t 0
    simp only [Nat.add_zero] at hf0
    rw [hf0, hformula t L] at hc
    by_contra hn
    have hn' : (D : ℝ) * R L t < (k : ℝ) * R 0 t := lt_of_not_ge hn
    have hp := mul_pos ht (sub_pos.mpr hn')
    nlinarith only [hc, hp]
  have he : (k : ℝ) ≤ (D : ℝ) := by
    simpa using le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (hlim 0)) (tendsto_const_nhds.mul (hlim L)) hh
  exact_mod_cast he

/-- The sharp product-of-degrees bound for any finite family of distinct
nonsingular real zeros. No hypothesis on the dimension of other components. -/
theorem finite_nonsingular_bound {N k : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (x : Fin k → Space N) (hinj : Function.Injective x)
    (hx : ∀ j, polynomialSystem P (x j) = 0)
    (hr : ∀ j, Function.Surjective (fderiv ℝ (polynomialSystem P) (x j))) :
    k ≤ degreeProduct P := by
  classical
  by_cases hk : k = 0
  · subst k; exact Nat.zero_le _
  have hd (i : ι) : 0 < (P i).totalDegree :=
    degree_pos_of_surjective P (x ⟨0, Nat.pos_of_ne_zero hk⟩) (hr _) i
  obtain ⟨g, hg⟩ := exists_interpolation_family x hinj
  obtain ⟨L, hL⟩ := weighted_dimension_inequality hι P hd x hx hr g hg
  apply bound_of_simplex_growth k (degreeProduct P) L N
  intro t
  letI : Fintype (WeightedExponents ι (fun i => (P i).totalDegree) t) :=
    @Fintype.ofFinite _ (weightedExponents_finite _ hd t)
  have : Finite (WeightedExponents ι (fun _ => 1) t) :=
    weightedExponents_finite _ (fun _ => by decide) t
  letI : Fintype (WeightedExponents ι (fun _ => 1) t) := Fintype.ofFinite _
  have hc := card_simplex_le_weighted (fun i => (P i).totalDegree) hd t
  rw [card_simplex, hι] at hc
  have hl := hL t
  change k * Fintype.card (WeightedExponents ι (fun i => (P i).totalDegree) t) ≤ _ at hl
  change (t + N).choose N ≤ degreeProduct P *
    Fintype.card (WeightedExponents ι (fun i => (P i).totalDegree) t) at hc
  nlinarith

/-- Nonsingular real affine Bézout, including zero-degree and empty systems. -/
theorem bezout_nonsingular_real {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ) :
    ({x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  obtain ⟨x, hx, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ k).mp hk
  exact_mod_cast finite_nonsingular_bound hι P x hinj (fun i => (hx i).1) (fun i => (hx i).2)

end MultilinearRotationalCurvature.Bezout
