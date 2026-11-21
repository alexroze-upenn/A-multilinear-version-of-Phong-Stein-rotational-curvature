/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Analytic steps of the proof of BLInequalityLemma: inverse-power layer cake
and the exponential-tail estimates used after the sublevel decomposition. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MultilinearRotationalCurvature

/-- Layer cake for the inverse powers used in Ω/Q. This version uses the
positive radius variable; the manuscript subsequently changes it to exp(t). -/
theorem inverse_power_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (hg : AEMeasurable g μ)
    (hpos : ∀ x, 0 < g x) (d : ℝ) (hd : 0 < d) :
    (∫⁻ x, ENNReal.ofReal (g x ^ (-d)) ∂μ) =
      ENNReal.ofReal d * ∫⁻ t in Ioi (0 : ℝ),
        μ {x | g x ≤ t⁻¹} * ENNReal.ofReal (t ^ (d - 1)) := by
  simp_rw [Real.rpow_neg_eq_inv_rpow]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
    (Filter.Eventually.of_forall fun x => (inv_pos.mpr (hpos x)).le) hg.inv hd]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hs : {x | t ≤ (g x)⁻¹} = {x | g x ≤ t⁻¹} :=
    Set.ext fun x => le_inv_comm₀ ht (hpos x)
  simp only [hs]

/-- Exact integral appearing in each flag interval. -/
theorem flag_tail_integral (d c t₀ S : ℝ) (hc : c < d) :
    (∫ t : ℝ in Ioi t₀, Real.exp (-S - (d - c) * t)) =
      Real.exp (-S - (d - c) * t₀) / (d - c) := by
  have heq : (fun t : ℝ => Real.exp (-S - (d - c) * t)) =
      fun t => Real.exp (-S) * Real.exp (-(d - c) * t) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hc)) t₀]
  rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The strict dimension gap c ≤ d-1 prevents a logarithmic loss. -/
theorem flag_tail_bound (d c t₀ S : ℝ) (hc : 1 ≤ d - c) :
    (∫ t : ℝ in Ioi t₀, Real.exp (-S - (d - c) * t)) ≤
      Real.exp (-S - (d - c) * t₀) := by
  rw [flag_tail_integral d c t₀ S (by linarith)]
  exact div_le_self (Real.exp_pos _).le hc

end MultilinearRotationalCurvature
