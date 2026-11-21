/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLCutoffs

/-! Local bounds with pivots and cutoffs frozen at the center. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MultilinearRotationalCurvature

/-- The fixed coordinate-row selector. -/
def rowSelector {r n : ℕ} (pivot : Fin r → Fin n) : Space n →L[ℝ] Space r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => EuclideanSpace.proj (pivot j)))

@[simp] theorem rowSelector_apply {r n : ℕ} (pivot : Fin r → Fin n)
    (x : Space n) (j : Fin r) : rowSelector pivot x j = x (pivot j) := rfl

/-- An invertible center selection yields one sublevel constant on a whole
neighborhood, using exactly the same pivots even when other ranks change. -/
theorem local_uniform_sublevel {r n : ℕ} (B₀ : Space r →L[ℝ] Space n)
    (A₀ : Space r ≃L[ℝ] Space r) (pivot : Fin r → Fin n)
    (hrow : ∀ x j, A₀ x j = B₀ x (pivot j)) (ε₀ : ℝ) (hε : 0 < ε₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : (Space r →L[ℝ] Space n) × ℝ in 𝓝 (B₀, ε₀),
      ∀ (v : Space n) (lam : Fin n → ℝ) (t : ℝ),
        volume {x : Space r | ‖x‖ ≤ z.2 ∧ anisotropicAffineNorm z.1 v lam x ≤ Real.exp t} ≤
          ENNReal.ofReal C * ∏ j, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot j)))) := by
  let R := rowSelector pivot
  have hmap : R.comp B₀ = A₀.toContinuousLinearMap := by
    ext x j
    exact (hrow x j).symm
  let δ := |(R.comp B₀).toLinearMap.det|
  let N := ‖R.comp B₀‖+1
  let E := ε₀+1
  have hδ : 0 < δ := by
    have hh := congrArg (fun F : Space r →L[ℝ] Space r => |F.toLinearMap.det|) hmap
    calc
      0 < |A₀.toLinearEquiv.toLinearMap.det| :=
        abs_pos.mpr (LinearEquiv.isUnit_det' A₀.toLinearEquiv).ne_zero
      _ = δ := hh.symm
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 < E := by dsimp [E]; linarith
  let C := (2/δ) * (2 * max 1 (N*E))^r
  refine ⟨C, mul_pos (div_pos (by norm_num) hδ) (pow_pos (by positivity) _), ?_⟩
  have hcont : Continuous (fun z : (Space r →L[ℝ] Space n) × ℝ => R.comp z.1) := by fun_prop
  have hdcont : Continuous (fun z : (Space r →L[ℝ] Space n) × ℝ =>
      |(R.comp z.1).toLinearMap.det|) := Continuous.abs (ContinuousLinearMap.continuous_det.comp hcont)
  have hd : {z : (Space r →L[ℝ] Space n) × ℝ | δ/2 < |(R.comp z.1).toLinearMap.det|} ∈
      𝓝 (B₀, ε₀) := (isOpen_lt continuous_const hdcont).mem_nhds (by change δ/2 < δ; linarith)
  have hnorm : {z : (Space r →L[ℝ] Space n) × ℝ | ‖R.comp z.1‖ < N} ∈ 𝓝 (B₀, ε₀) :=
    (isOpen_lt hcont.norm continuous_const).mem_nhds (by dsimp [N]; linarith)
  have heps : {z : (Space r →L[ℝ] Space n) × ℝ | z.2 < E} ∈ 𝓝 (B₀, ε₀) :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (by dsimp [E]; linarith)
  filter_upwards [hd, hnorm, heps] with z hdz hnz hez
  have hzpos : 0 < |(R.comp z.1).toLinearMap.det| := (half_pos hδ).trans hdz
  let A : Space r ≃L[ℝ] Space r :=
    ((R.comp z.1).toLinearMap.equivOfDetNeZero (abs_pos.mp hzpos)).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap = R.comp z.1 := by ext x; rfl
  have hinv : |A.symm.toLinearEquiv.toLinearMap.det| ≤ 2/δ := by
    change |A.toLinearEquiv.symm.toLinearMap.det| ≤ 2/δ
    rw [LinearEquiv.det_coe_symm]
    have hh := congrArg (fun F : Space r →L[ℝ] Space r => F.toLinearMap.det) hA
    change |A.toContinuousLinearMap.toLinearMap.det⁻¹| ≤ 2/δ
    rw [hh, abs_inv]
    calc
      _ = 1 / |(R.comp z.1).toLinearMap.det| := (one_div _).symm
      _ ≤ 1 / (δ/2) := one_div_le_one_div_of_le (half_pos hδ) hdz.le
      _ = 2/δ := by ring
  have hM : ‖A.toContinuousLinearMap‖ * z.2 ≤ N*E := by
    rw [hA]
    exact (mul_le_mul_of_nonneg_left hez.le (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnz.le hE.le)
  have hb : 2 * max 1 (‖A.toContinuousLinearMap‖*z.2) ≤ 2 * max 1 (N*E) :=
    mul_le_mul_of_nonneg_left (max_le_max_left 1 hM) (by norm_num)
  have hc : ENNReal.ofReal |A.symm.toLinearEquiv.toLinearMap.det| *
      ENNReal.ofReal (2*max 1 (‖A.toContinuousLinearMap‖*z.2))^r ≤ ENNReal.ofReal C := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (div_nonneg (by norm_num) hδ.le), ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv)
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hb) r)
  intro v lam t
  have hh := anisotropic_affine_sublevel_normalized z.1 v A pivot
    (fun x j => by rw [← rowSelector_apply pivot (z.1 x) j]; exact congrArg (fun f : Space r →L[ℝ] Space r => f x j) hA)
    z.2 t lam
  exact hh.trans (mul_le_mul' hc le_rfl)

/-- Strict separation on the center ball persists on nearby balls. Scaling
by the varying radius compares all parameters on the fixed unit ball. -/
theorem local_uniform_separation {r n : ℕ}
    (v₀ : Space n) (B₀ : Space r →L[ℝ] Space n) (ε₀ : ℝ) (hε : 0 < ε₀)
    (V : Submodule ℝ (Space n)) (b : ℝ) (hb : 0 < b)
    (hsep : ∀ x : Space r, ‖x‖ ≤ ε₀ → b < Metric.infDist (v₀+B₀ x) (V : Set (Space n))) :
    ∀ᶠ z : Space n × (Space r →L[ℝ] Space n) × ℝ in 𝓝 (v₀, B₀, ε₀),
      0 < z.2.2 ∧ ∀ x : Space r, ‖x‖ ≤ z.2.2 →
        b/2 < Metric.infDist (z.1+z.2.1 x) (V : Set (Space n)) := by
  have hv : {z : Space n × (Space r →L[ℝ] Space n) × ℝ | ‖z.1-v₀‖ < b/4} ∈
      𝓝 (v₀, B₀, ε₀) :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds
      (by simp; linarith)
  have hB : {z : Space n × (Space r →L[ℝ] Space n) × ℝ |
      ‖z.2.2 • z.2.1 - ε₀ • B₀‖ < b/4} ∈ 𝓝 (v₀, B₀, ε₀) := by
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    simp
    linarith
  have he : {z : Space n × (Space r →L[ℝ] Space n) × ℝ | 0 < z.2.2} ∈
      𝓝 (v₀, B₀, ε₀) := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hε
  filter_upwards [hv, hB, he] with z hvz hBz hez
  refine ⟨hez, ?_⟩
  intro x hx
  let y := z.2.2⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    change ‖z.2.2⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hez, mul_comm]
    exact (div_le_one hez).mpr hx
  have hy₀ : ‖ε₀ • y‖ ≤ ε₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hy
  have hre : z.2.2 • y = x := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hez.ne', one_smul]
  let L := z.2.2 • z.2.1 - ε₀ • B₀
  have hid : (z.1+z.2.1 x) - (v₀+B₀ (ε₀ • y)) = (z.1-v₀) + L y := by
    rw [← hre]
    simp only [L, map_smul, sub_apply, smul_apply]
    abel
  have hd : dist (z.1+z.2.1 x) (v₀+B₀ (ε₀ • y)) < b/2 := by
    rw [dist_eq_norm, hid]
    have hnorm : ‖L y‖ ≤ ‖L‖ := (L.le_opNorm y).trans
      (mul_le_of_le_one_right (norm_nonneg _) hy)
    have hh := norm_add_le (z.1-v₀) (L y)
    change ‖L‖ < b/4 at hBz
    linarith
  have htri := Metric.infDist_le_infDist_add_dist
    (x := v₀+B₀ (ε₀ • y)) (y := z.1+z.2.1 x) (s := (V : Set (Space n)))
  rw [dist_comm] at htri
  linarith [hsep (ε₀ • y) hy₀]

/-- A fixed geometric separation converts to every ordered anisotropic norm. -/
theorem separation_weighted_lower {n : ℕ} (lam : Fin n → ℝ) (horder : Antitone lam)
    (j : Fin n) (z : Space n) (a b : ℝ) (hab : a ≤ b)
    (hb : b ≤ Metric.infDist z (trailingFlag n (j.val+1) : Set (Space n))) :
    a * Real.exp (lam j) ≤ ‖WithLp.toLp 2 (fun i => Real.exp (lam i)*z i)‖ := by
  have hd := hb.trans (infDist_trailingFlag_le_weighted_norm lam horder j z)
  have hh := mul_le_mul_of_nonneg_left hd (Real.exp_pos (lam j)).le
  have hex : Real.exp (lam j) * Real.exp (-lam j) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, hex, one_mul] at hh
  exact (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le).trans
    (by simpa only [mul_comm] using hh)

/-- Local uniform analytic data, with all pivots, prefix ranks, and cutoffs
frozen at the admissible center. Only the affine data and radius vary. -/
theorem local_uniform_admissible_data {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ (τ : Fin m → Fin n) (pivot : ∀ k : Fin m, Fin (r k) → Fin n)
      (C : Fin m → ℝ) (a : ℝ), (∀ k, 0 < C k) ∧ 0 < a ∧ a ≤ 1 ∧
      (∀ k q, q ≤ n → rowRank (D₀.2.1 k) q = pivotCount (pivot k) q) ∧
      (∀ q ≤ n, (∑ k, if q ≤ (τ k).val then
        p k * (((r k : ℝ)+1) - (rowRank (D₀.2.1 k) q : ℝ)) else 0) ≤ (n : ℝ)-q) ∧
      ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀, ∀ k,
        (∀ (lam : Fin n → ℝ) (t : ℝ),
          volume {x : Space (r k) | ‖x‖ ≤ D.2.2 ∧
            anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x ≤ Real.exp t} ≤
            ENNReal.ofReal (C k) * ∏ j,
              ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k j))))) ∧
        (∀ (lam : Fin n → ℝ), Antitone lam → ∀ x : Space (r k), ‖x‖ ≤ D.2.2 →
          a * Real.exp (lam (τ k)) ≤ anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) := by
  classical
  choose τ hchar hsep using fun k => exists_admissible_cutoff r p hp D₀ hD k
  choose A pivot _ hrow hrank using fun k => exists_flag_row_coordinates (D₀.2.1 k) (hD.2.1 k)
  choose C hC hsub using fun k => local_uniform_sublevel
    (D₀.2.1 k) (A k) (pivot k) (hrow k) D₀.2.2 hD.1
  let a := min 1 (D₀.2.2/4)
  have ha : 0 < a := lt_min zero_lt_one (by linarith [hD.1])
  refine ⟨τ, pivot, C, a, hC, ha, min_le_left _ _, hrank, ?_, ?_⟩
  · intro q hq
    have hh := admissible_nearFlag_dimension r p hp D₀ hD q hq
    simpa only [fun k => hchar k q hq] using hh
  · have hsubE (k : Fin m) : ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
        ∀ (v : Space n) (lam : Fin n → ℝ) (t : ℝ),
          volume {x : Space (r k) | ‖x‖ ≤ D.2.2 ∧
            anisotropicAffineNorm (D.2.1 k) v lam x ≤ Real.exp t} ≤
            ENNReal.ofReal (C k) * ∏ j,
              ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k j)))) := by
      have hc : Continuous (fun D : BLParameters (n := n) r => (D.2.1 k, D.2.2)) := by fun_prop
      exact hc.continuousAt.eventually (hsub k)
    have hsepE (k : Fin m) : ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
        0 < D.2.2 ∧ ∀ x : Space (r k), ‖x‖ ≤ D.2.2 → D₀.2.2/4 <
          Metric.infDist (D.1 k+D.2.1 k x) (trailingFlag n ((τ k).val+1) : Set (Space n)) := by
      have hc : Continuous (fun D : BLParameters (n := n) r => (D.1 k, D.2.1 k, D.2.2)) := by fun_prop
      have hh := local_uniform_separation (D₀.1 k) (D₀.2.1 k) D₀.2.2 hD.1
        (trailingFlag n ((τ k).val+1)) (D₀.2.2/2) (half_pos hD.1) (hsep k)
      have hh' := hc.continuousAt.eventually hh
      simpa only [div_div, show (2 : ℝ)*2 = 4 by norm_num] using hh'
    filter_upwards [eventually_all.mpr hsubE, eventually_all.mpr hsepE] with D hsubD hsepD
    intro k
    refine ⟨fun lam t => hsubD k (D.1 k) lam t, ?_⟩
    intro lam horder x hx
    exact separation_weighted_lower lam horder (τ k) (D.1 k+D.2.1 k x)
      a (D₀.2.2/4) (min_le_right _ _) (((hsepD k).2 x hx).le)

/-- Local uniform layer cake, with the flag exponents and dimension
inequalities taken at the center rather than at the varying parameter. -/
theorem local_uniform_layercake {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ (τ : Fin m → Fin n) (M : Fin m → ℝ), (∀ k, 0 < M k) ∧
      (∀ q ≤ n, (∑ k, if q ≤ (τ k).val then
        p k * (((r k : ℝ)+1) - (rowRank (D₀.2.1 k) q : ℝ)) else 0) ≤ (n : ℝ)-q) ∧
      ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀, ∀ k (lam : Fin n → ℝ), Antitone lam →
        (∫ x in Metric.closedBall 0 D.2.2,
          (anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) ^ (-((r k : ℝ)+1))) ≤
          M k * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ k),
            Real.exp (-flagWeight (D₀.2.1 k) lam j.val -
              (((r k : ℝ)+1)-(rowRank (D₀.2.1 k) j.val : ℝ))*lam j) := by
  obtain ⟨τ, pivot, C, a, hC, ha, haone, hrank, hdim, hlocal⟩ :=
    local_uniform_admissible_data r p hp D₀ hD
  let M : Fin m → ℝ := fun k => a ^ (-((r k : ℝ)+1))*((r k : ℝ)+1)*C k
  have hM (k : Fin m) : 0 < M k := by
    dsimp [M]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ha _) (by positivity)) (hC k)
  refine ⟨τ, M, hM, hdim, ?_⟩
  filter_upwards [hlocal] with D hDlocal
  intro k lam horder
  let g := anisotropicAffineNorm (D.2.1 k) (D.1 k) lam
  let μ : Measure (Space (r k)) := volume.restrict (Metric.closedBall 0 D.2.2)
  have hg : Continuous g := continuous_anisotropicAffineNorm _ _ _
  have hlo : ∀ᵐ x ∂μ, a * Real.exp (lam (τ k)) ≤ g x := by
    filter_upwards [self_mem_ae_restrict (measurableSet_closedBall :
      MeasurableSet (Metric.closedBall (0 : Space (r k)) D.2.2))] with x hx
    exact (hDlocal k).2 lam horder x
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hsub (t : ℝ) : μ {x | g x ≤ Real.exp t} ≤ ENNReal.ofReal (C k) *
      ∏ j, ENNReal.ofReal (min 1 (Real.exp (t-lam (pivot k j)))) := by
    rw [Measure.restrict_apply (isClosed_le hg continuous_const).measurableSet]
    apply le_trans (measure_mono ?_) ((hDlocal k).1 lam t)
    intro x hx
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2, hx.1⟩
  have hh := layercake_pivot_integral_bound μ g hg.measurable.aemeasurable
    (pivot k) lam horder (τ k) ((r k : ℝ)+1) le_rfl (C k) (hC k).le a ha haone hlo hsub
  have hc (j : Fin n) : (pivotCount (pivot k) j.val : ℝ) = (rowRank (D₀.2.1 k) j.val : ℝ) := by
    rw [← hrank k j.val (Nat.le_of_lt j.isLt)]
  simp_rw [pivotWeight_eq_flagWeight (D₀.2.1 k) (pivot k) (hrank k) lam, hc] at hh
  exact hh

end MultilinearRotationalCurvature
