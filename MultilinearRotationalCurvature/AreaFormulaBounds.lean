/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaLinear

/-! Local measure expansion bounds, including rank-deficient linearizations. -/
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal
namespace MultilinearRotationalCurvature.AreaFormula

/-- An injective rectangular linear map supplies a uniformly controlled source metric. -/
theorem exists_norm_bound {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n) (hA : Function.Injective A) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ u, ‖u‖ ≤ c * ‖A u‖ := by
  obtain ⟨c,hc,h⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  refine ⟨c,hc,fun u => ?_⟩
  have hh := h.le_mul_dist u 0
  change dist u 0 ≤ c * dist (A u) (A 0) at hh
  simpa only [dist_zero_right,map_zero] using hh

/-- Upper area comparison for any linearization, including singular maps. -/
theorem image_le_linear_area_add_error {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (s : Set (Euclidean r)) (f : Euclidean r → Euclidean n),
      ApproximatesLinearOn f A s δ →
      Measure.euclideanHausdorffMeasure r (f '' s) ≤
        (ENNReal.ofReal A.toLinearMap.normDet + ε) * volume s := by
  classical
  have hε' : (0 : ℝ) < ε := hε
  by_cases hinj : Function.Injective A
  · obtain ⟨c,hc,hbound⟩ := exists_norm_bound A hinj
    obtain ⟨U,σ,hσ,hfactor⟩ := exists_norm_factor A
    let B := (coordinateScale σ).comp U.toContinuousLinearEquiv.toContinuousLinearMap
    have hnorm (x : Euclidean r) : ‖A x‖ = ‖B x‖ := hfactor x
    have hB : Function.Injective B := by
      intro x y hxy
      apply hinj
      apply sub_eq_zero.mp
      have hz : ‖A (x-y)‖ = 0 := by rw [hnorm,map_sub,hxy,sub_self,norm_zero]
      simpa only [map_sub] using norm_eq_zero.mp hz
    have hJ : B.toLinearMap.normDet = A.toLinearMap.normDet :=
      (normDet_eq_of_norm_eq A B hnorm).symm
    have ht : ContinuousAt (fun a : ℝ => (1+a)^r * A.toLinearMap.normDet) 0 := by fun_prop
    have he : ∀ᶠ a : ℝ in 𝓝[>] 0,
        (1+a)^r * A.toLinearMap.normDet < A.toLinearMap.normDet + ε := by
      apply nhdsWithin_le_nhds
      exact ht.eventually (gt_mem_nhds (by simpa using lt_add_of_pos_right A.toLinearMap.normDet hε'))
    obtain ⟨a,ha,ha0⟩ := (he.and self_mem_nhdsWithin).exists
    let δ : ℝ≥0 := ⟨a/c, (div_pos ha0 (show (0:ℝ)<c from hc)).le⟩
    let K : ℝ≥0 := ⟨1+a, by linarith⟩
    refine ⟨δ,div_pos ha0 hc,?_⟩
    intro s f hf
    have hh := approximate_image_le A B hB s f δ hf K (fun u => ?_)
    · calc
        _ ≤ (K : ℝ≥0∞)^r * ENNReal.ofReal A.toLinearMap.normDet * volume s := by
          simpa only [hJ] using hh
        _ ≤ _ := by
          apply mul_le_mul' _ le_rfl
          calc
            _ = ENNReal.ofReal ((1+a)^r * A.toLinearMap.normDet) := by
              rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) r),
                ENNReal.ofReal_pow (by linarith : 0 ≤ 1+a)]
              rw [show ENNReal.ofReal (1+a) = (K:ℝ≥0∞) from @ENNReal.ofReal_coe_nnreal K]
            _ ≤ ENNReal.ofReal (A.toLinearMap.normDet + ε) := ENNReal.ofReal_le_ofReal ha.le
            _ = _ := by rw [ENNReal.ofReal_add A.toLinearMap.normDet_nonneg (NNReal.coe_nonneg ε)]; simp

    · have hb := mul_le_mul_of_nonneg_left (hbound u) (NNReal.coe_nonneg δ)
      have hd : (δ : ℝ) * c = a := div_mul_cancel₀ a (ne_of_gt hc)
      rw [← mul_assoc,hd] at hb
      change ‖A u‖ + (δ:ℝ)*‖u‖ ≤ (1+a)*‖B u‖
      rw [← hnorm]
      nlinarith
  · have hJ : A.toLinearMap.normDet = 0 := by
      by_contra hz
      exact hinj ((A.toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hz)
    obtain ⟨B,hB,hB0,hmetric⟩ := exists_regularized_metric A
    have hc : ContinuousAt (fun t => (2:ℝ)^r * (B t).toLinearMap.normDet) 0 :=
      continuousAt_const.mul (continuous_normDet.continuousAt.comp hB.continuousAt)
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (2:ℝ)^r * (B t).toLinearMap.normDet < ε := by
      apply nhdsWithin_le_nhds
      have h0 : (2:ℝ)^r * (B 0).toLinearMap.normDet < ε := by
        simpa only [hB0,hJ,mul_zero] using hε'
      exact hc.eventually (gt_mem_nhds h0)
    obtain ⟨t,ht,ht0⟩ := (he.and self_mem_nhdsWithin).exists
    let δ : ℝ≥0 := ⟨t,ht0.le⟩
    refine ⟨δ,ht0,?_⟩
    intro s f hf
    have hh := approximate_image_le A (B t) (hmetric t ht0).1 s f δ hf 2 (fun u => by
      have h₁ := (hmetric t ht0).2.1 u
      have h₂ := (hmetric t ht0).2.2 u
      change ‖A u‖ + t*‖u‖ ≤ 2*‖B t u‖
      linarith)
    calc
      _ ≤ (2:ℝ≥0∞)^r * ENNReal.ofReal (B t).toLinearMap.normDet * volume s := hh
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        rw [hJ,ENNReal.ofReal_zero,zero_add]
        rw [show (2:ℝ≥0∞)^r = ENNReal.ofReal ((2:ℝ)^r) by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        exact (ENNReal.ofReal_le_ofReal ht.le).trans_eq (by simp)

/-- Quantitative lower comparison, obtained by applying the relative
Lipschitz bound in the reverse direction. -/
theorem approximate_image_ge {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n)
    (hinj : Function.Injective A) (c : ℝ≥0) (hc : 0 < c)
    (hbound : ∀ u, ‖u‖ ≤ c * ‖A u‖) (b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (s : Set (Euclidean r)) (f : Euclidean r → Euclidean n)
    (hf : ApproximatesLinearOn f A s ⟨(1-b)/c, (div_pos (sub_pos.mpr hb1) hc).le⟩) :
    ENNReal.ofReal (b^r * A.toLinearMap.normDet) * volume s ≤
      Measure.euclideanHausdorffMeasure r (f '' s) := by
  have hnorm x (hx : x ∈ s) y (hy : y ∈ s) :
      b * ‖A (x-y)‖ ≤ ‖f x-f y‖ := by
    have h₀ : ‖A (x-y)‖ ≤ ‖f x-f y‖ + ‖f x-f y-A (x-y)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f x-f y) (f x-f y-A (x-y))
    have h₁ := hf x hx y hy
    have h₂ := mul_le_mul_of_nonneg_left (hbound (x-y))
      (div_pos (sub_pos.mpr hb1) (show (0:ℝ)<c from hc)).le
    have he : ((1-b)/(c:ℝ)) * c = 1-b := div_mul_cancel₀ _ (ne_of_gt hc)
    rw [← mul_assoc,he] at h₂
    change ‖f x-f y-A (x-y)‖ ≤ ((1-b)/(c:ℝ))*‖x-y‖ at h₁
    nlinarith
  have hfinj : InjOn f s := by
    intro x hx y hy hxy
    have hh := hnorm x hx y hy
    rw [hxy,sub_self,norm_zero] at hh
    have hz : ‖A (x-y)‖ = 0 := by nlinarith [norm_nonneg (A (x-y))]
    have hz' : A (x-y) = 0 := norm_eq_zero.mp hz
    exact sub_eq_zero.mp (hinj (by simpa only [map_zero] using hz'))
  let K : ℝ≥0 := ⟨b⁻¹, inv_nonneg.mpr hb.le⟩
  have hrel := image_measure_le_of_dist_le s f A hfinj K r (fun x hx y hy => by
    simp only [dist_eq_norm,← map_sub]
    change ‖A (x-y)‖ ≤ b⁻¹ * ‖f x-f y‖
    rw [← div_eq_inv_mul,le_div_iff₀ hb]
    simpa only [mul_comm] using hnorm x hx y hy)
  have hlin := A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  simp only [finrank_euclideanSpace_fin] at hlin
  change Measure.euclideanHausdorffMeasure r (A '' s) = _ at hlin
  rw [hlin] at hrel
  have hh := mul_le_mul' (le_refl (ENNReal.ofReal (b^r))) hrel
  have hcancel : ENNReal.ofReal (b^r) * (K:ℝ≥0∞)^r = 1 := by
    rw [show (K:ℝ≥0∞) = ENNReal.ofReal b⁻¹ from (@ENNReal.ofReal_coe_nnreal K).symm,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hb.le),
      ← ENNReal.ofReal_mul (pow_nonneg hb.le r), ← mul_pow, mul_inv_cancel₀ hb.ne',one_pow]
    simp
  simp only [← mul_assoc] at hh
  rw [hcancel, one_mul, ← ENNReal.ofReal_mul (pow_nonneg hb.le r)] at hh
  exact hh

/-- Lower area comparison with additive error, valid even at deficient rank. -/
theorem linear_area_le_image_add_error {r n : ℕ} (A : Euclidean r →L[ℝ] Euclidean n)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (s : Set (Euclidean r)) (f : Euclidean r → Euclidean n),
      ApproximatesLinearOn f A s δ →
      ENNReal.ofReal A.toLinearMap.normDet * volume s ≤
        Measure.euclideanHausdorffMeasure r (f '' s) + ε * volume s := by
  classical
  by_cases hJ : A.toLinearMap.normDet = 0
  · exact ⟨1,by norm_num,fun s f _ => by simp only [hJ,ENNReal.ofReal_zero,zero_mul]; exact zero_le⟩
  have hinj : Function.Injective A := (A.toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hJ
  obtain ⟨c,hc,hbound⟩ := exists_norm_bound A hinj
  have he : ∀ᶠ b : ℝ in 𝓝[<] 1,
      A.toLinearMap.normDet < b^r * A.toLinearMap.normDet + ε ∧ 0 < b := by
    apply nhdsWithin_le_nhds
    have hh : ContinuousAt (fun b : ℝ => b^r * A.toLinearMap.normDet + ε) 1 := by fun_prop
    have hlt : A.toLinearMap.normDet < (1:ℝ)^r * A.toLinearMap.normDet + ε := by
      simpa only [one_pow,one_mul] using
        (lt_add_of_pos_right A.toLinearMap.normDet (show (0:ℝ)<ε from hε))
    exact (hh.eventually (lt_mem_nhds hlt)).and
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨b,⟨hbJ,hb⟩,hb1⟩ := (he.and self_mem_nhdsWithin).exists
  let δ : ℝ≥0 := ⟨(1-b)/c,(div_pos (sub_pos.mpr hb1) hc).le⟩
  refine ⟨δ,div_pos (sub_pos.mpr hb1) hc,?_⟩
  intro s f hf
  have hh := approximate_image_ge A hinj c hc hbound b hb hb1 s f hf
  calc
    _ ≤ ENNReal.ofReal (b^r * A.toLinearMap.normDet + ε) * volume s :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hbJ.le) le_rfl
    _ = ENNReal.ofReal (b^r * A.toLinearMap.normDet) * volume s + ε * volume s := by
      rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg hb.le _) A.toLinearMap.normDet_nonneg)
        (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal,add_mul]
    _ ≤ _ := add_le_add hh le_rfl

end MultilinearRotationalCurvature.AreaFormula
