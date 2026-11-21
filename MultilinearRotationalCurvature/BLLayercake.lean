/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLRows
import MultilinearRotationalCurvature.BLAnalytic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Logarithmic layer cake and finite flag-interval bounds. -/
noncomputable section
open Set MeasureTheory Module
open scoped ENNReal BigOperators
namespace MultilinearRotationalCurvature

/-- Layer cake after the logarithmic change of variable. -/
theorem inverse_power_log_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (hpos : ∀ᵐ x ∂μ, 0 < g x) (d : ℝ) (hd : 0 < d) :
    (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) =
      ENNReal.ofReal d * ∫⁻ t : ℝ,
        μ {x | g x ≤ Real.exp t} * ENNReal.ofReal (Real.exp (-d * t)) := by
  have hbase : (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) =
      ENNReal.ofReal d * ∫⁻ u in Ioi (0 : ℝ),
        μ {x | g x ≤ u⁻¹} * ENNReal.ofReal (u ^ (d-1)) := by
    simp_rw [Real.rpow_neg_eq_inv_rpow]
    rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
      (hpos.mono fun x hx => (inv_pos.mpr hx).le) hg.inv hd]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    congr 1
    apply measure_congr
    filter_upwards [hpos] with x hx
    exact propext (le_inv_comm₀ hu hx)
  rw [hbase]
  have himage : (fun t : ℝ => Real.exp (-t)) '' univ = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, _, rfl⟩; exact Real.exp_pos _
    · intro hu
      exact ⟨-Real.log u, mem_univ _, by simpa using Real.exp_log hu⟩
  have hderiv (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) univ t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hinj : InjOn (fun t : ℝ => Real.exp (-t)) univ := by
    intro x _ y _ h
    exact neg_injective (Real.exp_injective h)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ]
  congr 1
  apply lintegral_congr
  intro t
  have hi : (Real.exp (-t))⁻¹ = Real.exp t := by rw [← Real.exp_neg, neg_neg]
  have hw : Real.exp (-t) * (Real.exp (-t)) ^ (d-1) = Real.exp (-d*t) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  simp only [hi, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hw]

/-- The exponential-tail calculation in nonnegative integral form. -/
theorem flag_tail_lintegral (d c L S : ℝ) (hc : c < d) :
    (∫⁻ t : ℝ in Ioi L, ENNReal.ofReal (Real.exp (-S - (d-c)*t))) =
      ENNReal.ofReal (Real.exp (-S - (d-c)*L) / (d-c)) := by
  have heq : (fun t : ℝ => Real.exp (-S - (d-c)*t)) =
      fun t => Real.exp (-S) * Real.exp (-(d-c)*t) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-S - (d-c)*t)) (Ioi L) := by
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(d-c) < 0) L).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    flag_tail_integral d c L S hc]

/-- The dimension gap bounds each interval by its lower endpoint term. -/
theorem flag_tail_lintegral_bound (d c L S : ℝ) (hc : 1 ≤ d-c) :
    (∫⁻ t : ℝ in Ioi L, ENNReal.ofReal (Real.exp (-S - (d-c)*t))) ≤
      ENNReal.ofReal (Real.exp (-S - (d-c)*L)) := by
  rw [flag_tail_lintegral d c L S (by linarith)]
  exact ENNReal.ofReal_le_ofReal (div_le_self (Real.exp_pos _).le hc)

/-- A lower bound on the kernel truncates logarithmic layer cake. The
endpoint has zero Lebesgue measure, so a non-strict lower bound suffices. -/
theorem inverse_power_log_layercake_truncated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (hpos : ∀ᵐ x ∂μ, 0 < g x) (d : ℝ) (hd : 0 < d) (L : ℝ)
    (hlower : ∀ᵐ x ∂μ, Real.exp L ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) =
      ENNReal.ofReal d * ∫⁻ t : ℝ in Ioi L,
        μ {x | g x ≤ Real.exp t} * ENNReal.ofReal (Real.exp (-d*t)) := by
  rw [inverse_power_log_layercake μ g hg hpos d hd]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne L] with t ht
  by_cases h : L < t
  · rw [indicator_of_mem h]
  · have hlt : t < L := lt_of_le_of_ne (le_of_not_gt h) ht
    have he : μ {x | g x ≤ Real.exp t} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hlower] with x hx
      exact fun hxt => (not_le_of_gt (Real.exp_lt_exp.mpr hlt)) (hx.trans hxt)
    rw [indicator_of_notMem (show t ∉ Ioi L from h), he, zero_mul]

/-- Finite flag assembly: it suffices to dominate each point by one of
finitely many exponential tails. No measurability of F is required. -/
theorem finite_flag_tail_bound {ι : Type*} (J : Finset ι)
    (F : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (d lower : ℝ) (L S c : ι → ℝ)
    (hc : ∀ j ∈ J, 1 ≤ d-c j)
    (hbound : ∀ t, lower < t → ∃ j ∈ J, L j < t ∧
      F t ≤ C * ENNReal.ofReal (Real.exp (-S j - (d-c j)*t))) :
    (∫⁻ t in Ioi lower, F t) ≤
      C * ∑ j ∈ J, ENNReal.ofReal (Real.exp (-S j - (d-c j)*L j)) := by
  classical
  let f : ι → ℝ → ℝ≥0∞ := fun j t =>
    (Ioi (L j)).indicator
      (fun u => C * ENNReal.ofReal (Real.exp (-S j - (d-c j)*u))) t
  have hm (j : ι) : Measurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-S j - (d-c j)*t))) := by fun_prop
  have hpoint (t : ℝ) : (Ioi lower).indicator F t ≤ ∑ j ∈ J, f j t := by
    by_cases ht : lower < t
    · obtain ⟨j, hj, hL, hF⟩ := hbound t ht
      rw [indicator_of_mem ht]
      exact hF.trans (by
        simpa only [f, indicator_of_mem (show t ∈ Ioi (L j) from hL)] using
          (Finset.single_le_sum (fun k _ => (bot_le : 0 ≤ f k t)) hj))
    · rw [indicator_of_notMem (show t ∉ Ioi lower from ht)]
      exact bot_le
  rw [← lintegral_indicator measurableSet_Ioi]
  calc
    _ ≤ ∫⁻ t, ∑ j ∈ J, f j t := lintegral_mono hpoint
    _ = ∑ j ∈ J, ∫⁻ t, f j t :=
      lintegral_finsetSum J (fun j _ => (measurable_const.mul (hm j)).indicator measurableSet_Ioi)
    _ ≤ ∑ j ∈ J, C * ENNReal.ofReal (Real.exp (-S j - (d-c j)*L j)) := by
      apply Finset.sum_le_sum
      intro j hj
      dsimp [f]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul C (hm j)]
      exact mul_le_mul' le_rfl (flag_tail_lintegral_bound d (c j) (L j) (S j) (hc j hj))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A point above the cutoff lies in one of the retained flag intervals. -/
theorem exists_flag_interval {n : ℕ} (lam : Fin n → ℝ) (τ : Fin n)
    (t : ℝ) (ht : lam τ < t) :
    ∃ j : Fin n, j ≤ τ ∧ lam j < t ∧ ∀ i < j, t ≤ lam i := by
  classical
  let s := Finset.univ.filter (fun j => lam j < t)
  have hτ : τ ∈ s := by simp [s, ht]
  have hs : s.Nonempty := ⟨τ, hτ⟩
  refine ⟨s.min' hs, s.min'_le τ hτ, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro i hi
  by_contra h
  have himem : i ∈ s := by simp [s, lt_of_not_ge h]
  exact (not_le_of_gt hi) (s.min'_le i himem)

/-- Number of pivots among the first q rows. -/
def pivotCount {r n : ℕ} (pivot : Fin r → Fin n) (q : ℕ) : ℕ :=
  Fintype.card {k : Fin r // (pivot k).val < q}

/-- Sum of the singular exponents at the pivots among the first q rows. -/
def pivotWeight {r n : ℕ} (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (q : ℕ) : ℝ :=
  ∑ k, if (pivot k).val < q then lam (pivot k) else 0

/-- Exact exponential form of the truncated pivot product on a flag interval. -/
theorem pivot_product_on_flag_interval {r n : ℕ}
    (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (horder : Antitone lam)
    (j : Fin n) (t : ℝ) (hlo : lam j ≤ t) (hhi : ∀ i < j, t ≤ lam i) :
    (∏ k, min 1 (Real.exp (t-lam (pivot k)))) =
      Real.exp (-pivotWeight pivot lam j.val + (pivotCount pivot j.val : ℝ)*t) := by
  classical
  have hp (k : Fin r) : min 1 (Real.exp (t-lam (pivot k))) =
      Real.exp (if (pivot k).val < j.val then t-lam (pivot k) else 0) := by
    by_cases h : (pivot k).val < j.val
    · rw [ite_eq_left h, min_eq_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hhi _ h)))]
    · have hvalue : lam (pivot k) ≤ t := (horder (le_of_not_gt h)).trans hlo
      rw [ite_eq_right h, Real.exp_zero,
        min_eq_left (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hvalue))]
  simp_rw [hp]
  rw [← Real.exp_sum]
  congr 1
  have hc : (∑ k : Fin r, if (pivot k).val < j.val then t else 0) =
      (pivotCount pivot j.val : ℝ)*t := by
    simp [pivotCount, Fintype.card_subtype, Finset.sum_ite]
  have he (k : Fin r) : (if (pivot k).val < j.val then t-lam (pivot k) else 0) =
      (if (pivot k).val < j.val then t else 0) -
        (if (pivot k).val < j.val then lam (pivot k) else 0) := by split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hc]
  dsimp [pivotWeight]
  ring

/-- There can be no more active pivots than parameter dimensions. -/
theorem pivotCount_le {r n : ℕ} (pivot : Fin r → Fin n) (q : ℕ) :
    pivotCount pivot q ≤ r := by
  simpa [pivotCount] using Fintype.card_subtype_le (fun k : Fin r => (pivot k).val < q)

/-- The complete unshifted layer-cake estimate from the anisotropic sublevel
bound. The finite sum stops at the prescribed separation cutoff. -/
theorem layercake_pivot_bound {X : Type*} [MeasurableSpace X] {r n : ℕ}
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (horder : Antitone lam)
    (τ : Fin n) (d : ℝ) (hd : (r : ℝ)+1 ≤ d) (C : ℝ≥0∞)
    (hlower : ∀ᵐ x ∂μ, Real.exp (lam τ) ≤ g x)
    (hsub : ∀ t : ℝ, μ {x | g x ≤ Real.exp t} ≤
      C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k))))) :
    (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) ≤
      ENNReal.ofReal d * C *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
          ENNReal.ofReal (Real.exp (-pivotWeight pivot lam j.val -
            (d-(pivotCount pivot j.val : ℝ))*lam j)) := by
  have hdpos : 0 < d := by have := Nat.cast_nonneg (α := ℝ) r; linarith
  have hpos : ∀ᵐ x ∂μ, 0 < g x := hlower.mono fun x hx => (Real.exp_pos _).trans_le hx
  rw [inverse_power_log_layercake_truncated μ g hg hpos d hdpos (lam τ) hlower, mul_assoc]
  apply mul_le_mul' le_rfl
  apply finite_flag_tail_bound (Finset.univ.filter (fun j : Fin n => j ≤ τ))
    (fun t => μ {x | g x ≤ Real.exp t} * ENNReal.ofReal (Real.exp (-d*t)))
    C d (lam τ) lam (fun j => pivotWeight pivot lam j.val)
    (fun j => (pivotCount pivot j.val : ℝ))
  · intro j _
    have hh : (pivotCount pivot j.val : ℝ) ≤ r := by exact_mod_cast pivotCount_le pivot j.val
    linarith
  · intro t ht
    obtain ⟨j, hj, hL, hhi⟩ := exists_flag_interval lam τ t ht
    refine ⟨j, by simp [hj], hL, ?_⟩
    have hp : (∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k))))) =
        ENNReal.ofReal (Real.exp (-pivotWeight pivot lam j.val +
          (pivotCount pivot j.val : ℝ)*t)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => le_min zero_le_one (Real.exp_pos _).le),
        pivot_product_on_flag_interval pivot lam horder j t hL.le hhi]
    calc
      _ ≤ (C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k))))) *
          ENNReal.ofReal (Real.exp (-d*t)) := mul_le_mul' (hsub t) le_rfl
      _ = _ := by
        rw [hp, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        ring

/-- A separation factor a≤1 contributes exactly a⁻ᵈ. Rescaling the kernel
accounts for the logarithmic shift without dropping the shifted cutoff. -/
theorem layercake_pivot_bound_shifted {X : Type*} [MeasurableSpace X] {r n : ℕ}
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (horder : Antitone lam)
    (τ : Fin n) (d : ℝ) (hd : (r : ℝ)+1 ≤ d) (C : ℝ≥0∞)
    (a : ℝ) (ha : 0 < a) (haone : a ≤ 1)
    (hlower : ∀ᵐ x ∂μ, a * Real.exp (lam τ) ≤ g x)
    (hsub : ∀ t : ℝ, μ {x | g x ≤ Real.exp t} ≤
      C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k))))) :
    (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) ≤
      ENNReal.ofReal (a ^ (-d)) * ENNReal.ofReal d * C *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
          ENNReal.ofReal (Real.exp (-pivotWeight pivot lam j.val -
            (d-(pivotCount pivot j.val : ℝ))*lam j)) := by
  have hlo : ∀ᵐ x ∂μ, Real.exp (lam τ) ≤ g x / a := by
    filter_upwards [hlower] with x hx
    exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hx)
  have hsub' (t : ℝ) : μ {x | g x / a ≤ Real.exp t} ≤
      C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k)))) := by
    apply le_trans (measure_mono ?_) (hsub t)
    intro x hx
    exact ((div_le_iff₀ ha).mp hx).trans
      (by simpa using mul_le_mul_of_nonneg_left haone (Real.exp_pos t).le)
  have hscale : (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) =
      ENNReal.ofReal (a ^ (-d)) * ∫⁻ x, ENNReal.ofReal ((g x / a) ^ (-d)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hlower] with x hx
    have hxpos : 0 < g x := (mul_pos ha (Real.exp_pos _)).trans_le hx
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
      ← Real.mul_rpow ha.le (div_nonneg hxpos.le ha.le),
      mul_comm a (g x / a), div_mul_cancel₀ _ ha.ne']
  rw [hscale]
  simpa only [mul_assoc] using mul_le_mul' (le_rfl :
    ENNReal.ofReal (a ^ (-d)) ≤ ENNReal.ofReal (a ^ (-d)))
    (layercake_pivot_bound μ (fun x => g x/a) (hg.div_const a)
      pivot lam horder τ d hd C hlo hsub')

/-- The jump in prefix rank counts the pivots at that row. -/
theorem pivotCount_increment {r n : ℕ} (pivot : Fin r → Fin n) (i : Fin n) :
    (pivotCount pivot (i.val+1) : ℝ) - (pivotCount pivot i.val : ℝ) =
      ∑ k, if pivot k = i then (1 : ℝ) else 0 := by
  classical
  simp only [pivotCount, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hlt : (pivot k).val < i.val
  · have hs : (pivot k).val < i.val+1 := by omega
    have hne : pivot k ≠ i := by intro h; simp [h] at hlt
    simp [hlt, hs, hne]
  · by_cases he : pivot k = i
    · simp [he]
    · have hv : (pivot k).val ≠ i.val := fun h => he (Fin.ext h)
      have hs : ¬(pivot k).val < i.val+1 := by omega
      simp [hlt, hs, he]

/-- Rewriting the pivot weights entirely in terms of prefix-rank jumps. -/
theorem pivotWeight_eq_count_jumps {r n : ℕ}
    (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (q : ℕ) :
    pivotWeight pivot lam q = ∑ i : Fin n, if i.val < q then
      ((pivotCount pivot (i.val+1) : ℝ) - (pivotCount pivot i.val : ℝ))*lam i else 0 := by
  classical
  simp_rw [pivotCount_increment]
  have he (i : Fin n) : (if i.val < q then
      (∑ k, if pivot k = i then (1 : ℝ) else 0)*lam i else 0) =
      ∑ k, if pivot k = i then (if i.val < q then lam i else 0) else 0 := by
    by_cases h : i.val < q
    · simp only [ite_eq_left h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  dsimp [pivotWeight]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- Rank of the first q coordinate rows. -/
def rowRank {r n : ℕ} (B : Space r →L[ℝ] Space n) (q : ℕ) : ℕ :=
  finrank ℝ (Submodule.span ℝ (coordinateRow B '' rowPrefix n q))

/-- The weighted row-rank jumps appearing in the manuscript's flag exponent. -/
def flagWeight {r n : ℕ} (B : Space r →L[ℝ] Space n)
    (lam : Fin n → ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < q then
    ((rowRank B (i.val+1) : ℝ) - (rowRank B i.val : ℝ))*lam i else 0

/-- The automatically chosen pivots have exactly the manuscript's rank weights. -/
theorem pivotWeight_eq_flagWeight {r n : ℕ} (B : Space r →L[ℝ] Space n)
    (pivot : Fin r → Fin n)
    (hrank : ∀ q ≤ n, rowRank B q = pivotCount pivot q)
    (lam : Fin n → ℝ) (q : ℕ) :
    pivotWeight pivot lam q = flagWeight B lam q := by
  rw [pivotWeight_eq_count_jumps]
  dsimp [flagWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hrank (i.val+1) (by omega), ← hrank i.val (by omega)]

/-- Real-valued form of the shifted layer-cake bound. -/
theorem layercake_pivot_integral_bound {X : Type*} [MeasurableSpace X] {r n : ℕ}
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (pivot : Fin r → Fin n) (lam : Fin n → ℝ) (horder : Antitone lam)
    (τ : Fin n) (d : ℝ) (hd : (r : ℝ)+1 ≤ d) (C : ℝ) (hC : 0 ≤ C)
    (a : ℝ) (ha : 0 < a) (haone : a ≤ 1)
    (hlower : ∀ᵐ x ∂μ, a * Real.exp (lam τ) ≤ g x)
    (hsub : ∀ t : ℝ, μ {x | g x ≤ Real.exp t} ≤
      ENNReal.ofReal C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k))))) :
    (∫ x, g x ^ (-d) ∂μ) ≤ a ^ (-d)*d*C *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
        Real.exp (-pivotWeight pivot lam j.val - (d-(pivotCount pivot j.val : ℝ))*lam j) := by
  have hdpos : 0 < d := by have := Nat.cast_nonneg (α := ℝ) r; linarith
  have hapos : 0 ≤ a ^ (-d) := Real.rpow_nonneg ha.le _
  have hnonneg : 0 ≤ᵐ[μ] (fun x => g x ^ (-d)) := by
    filter_upwards [hlower] with x hx
    exact Real.rpow_nonneg ((mul_pos ha (Real.exp_pos _)).trans_le hx).le _
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hg.pow aemeasurable_const).aestronglyMeasurable]
  have hbound := layercake_pivot_bound_shifted μ g hg pivot lam horder τ d hd
    (ENNReal.ofReal C) a ha haone hlower hsub
  have he : ENNReal.ofReal (a ^ (-d)*d*C *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
        Real.exp (-pivotWeight pivot lam j.val - (d-(pivotCount pivot j.val : ℝ))*lam j)) =
      ENNReal.ofReal (a ^ (-d)) * ENNReal.ofReal d * ENNReal.ofReal C *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
          ENNReal.ofReal (Real.exp (-pivotWeight pivot lam j.val -
            (d-(pivotCount pivot j.val : ℝ))*lam j)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hapos hdpos.le) hC),
      ENNReal.ofReal_mul (mul_nonneg hapos hdpos.le), ENNReal.ofReal_mul hapos,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  rw [← he] at hbound
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hapos hdpos.le) hC)
    (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le))] using hh

/-- The anisotropic affine kernel before taking the inverse power. -/
def anisotropicAffineNorm {r n : ℕ} (B : Space r →L[ℝ] Space n)
    (v : Space n) (lam : Fin n → ℝ) (x : Space r) : ℝ :=
  ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))‖

@[fun_prop] theorem continuous_anisotropicAffineNorm {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (v : Space n) (lam : Fin n → ℝ) :
    Continuous (anisotropicAffineNorm B v lam) := by
  unfold anisotropicAffineNorm
  fun_prop

/-- Layer-cake bounds for the actual affine kernel on the parameter ball.
The constant and greedy row choice are constructed automatically. Only the
geometric separation cutoff is supplied. -/
theorem affine_layercake_bound {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (hB : Function.Injective B) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space n) (lam : Fin n → ℝ), Antitone lam →
      ∀ (τ : Fin n) (a : ℝ), 0 < a → a ≤ 1 →
      (∀ x : Space r, ‖x‖ ≤ ε →
        a * Real.exp (lam τ) ≤ anisotropicAffineNorm B v lam x) →
      IntegrableOn (fun x => (anisotropicAffineNorm B v lam x) ^ (-((r : ℝ)+1)))
        (Metric.closedBall 0 ε) ∧
      (∫ x in Metric.closedBall 0 ε,
        (anisotropicAffineNorm B v lam x) ^ (-((r : ℝ)+1))) ≤
        a ^ (-((r : ℝ)+1)) * ((r : ℝ)+1) * C *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ),
            Real.exp (-flagWeight B lam j.val -
              (((r : ℝ)+1)-(rowRank B j.val : ℝ))*lam j) := by
  obtain ⟨pivot, C, _, hC, hrank, hsub⟩ := anisotropic_affine_sublevel_of_injective B hB ε
  refine ⟨C, hC, ?_⟩
  intro v lam horder τ a ha haone hsep
  let g := anisotropicAffineNorm B v lam
  let μ : Measure (Space r) := volume.restrict (Metric.closedBall 0 ε)
  have hg : Continuous g := continuous_anisotropicAffineNorm B v lam
  have hlower : ∀ᵐ x ∂μ, a * Real.exp (lam τ) ≤ g x := by
    filter_upwards [self_mem_ae_restrict (measurableSet_closedBall :
      MeasurableSet (Metric.closedBall (0 : Space r) ε))] with x hx
    exact hsep x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hsub' (t : ℝ) : μ {x | g x ≤ Real.exp t} ≤
      ENNReal.ofReal C * ∏ k, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k)))) := by
    rw [Measure.restrict_apply (isClosed_le hg continuous_const).measurableSet]
    apply le_trans (measure_mono ?_) (hsub v t lam)
    intro x hx
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2, hx.1⟩
  have hrank' : ∀ q ≤ n, rowRank B q = pivotCount pivot q := hrank
  have hcount (j : Fin n) : (pivotCount pivot j.val : ℝ) = (rowRank B j.val : ℝ) := by
    rw [← hrank' j.val (Nat.le_of_lt j.isLt)]
  have hbound := layercake_pivot_integral_bound μ g hg.measurable.aemeasurable
    pivot lam horder τ ((r : ℝ)+1) le_rfl C hC.le a ha haone hlower hsub'
  simp_rw [pivotWeight_eq_flagWeight B pivot hrank' lam, hcount] at hbound
  refine ⟨?_, hbound⟩
  have hlin := layercake_pivot_bound_shifted μ g hg.measurable.aemeasurable
    pivot lam horder τ ((r : ℝ)+1) le_rfl (ENNReal.ofReal C) a ha haone hlower hsub'
  have hnonneg : 0 ≤ᵐ[μ] (fun x => g x ^ (-((r : ℝ)+1))) :=
    ae_of_all _ fun x => Real.rpow_nonneg (show 0 ≤ g x from norm_nonneg _) _
  refine ⟨(hg.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg]
  apply lt_of_le_of_lt hlin
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
    (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top)

end MultilinearRotationalCurvature
