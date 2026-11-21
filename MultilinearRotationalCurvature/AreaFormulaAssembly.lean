/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AreaFormulaBounds

/-! Countable-partition proof of the injective rectangular area formula.
The assembly follows Mathlib.MeasureTheory.Function.Jacobian (S. Gouëzel,
Apache 2.0), with the rectangular local comparisons proved in this project. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Filter Set Module Asymptotics TopologicalSpace
open scoped NNReal ENNReal Topology Pointwise Function
namespace MultilinearRotationalCurvature.AreaFormula
variable {r N : ℕ}
variable {s : Set (Euclidean r)} {f : (Euclidean r) → (Euclidean N)} {f' : (Euclidean r) → (Euclidean r) →L[ℝ] (Euclidean N)}

theorem local_area_data (A : (Euclidean r) →L[ℝ] (Euclidean N)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      (∀ B : (Euclidean r) →L[ℝ] (Euclidean N), ‖B-A‖ ≤ δ →
        |B.toLinearMap.normDet-A.toLinearMap.normDet| ≤ ε) ∧
      (∀ (t : Set (Euclidean r)) (g : (Euclidean r) → (Euclidean N)), ApproximatesLinearOn g A t δ →
        (euclideanHausdorffMeasure r : Measure (Euclidean N)) (g '' t) ≤ (ENNReal.ofReal A.toLinearMap.normDet+ε) * (volume : Measure (Euclidean r)) t) ∧
      (∀ (t : Set (Euclidean r)) (g : (Euclidean r) → (Euclidean N)), ApproximatesLinearOn g A t δ →
        ENNReal.ofReal A.toLinearMap.normDet * (volume : Measure (Euclidean r)) t ≤ (euclideanHausdorffMeasure r : Measure (Euclidean N)) (g '' t)+ε*(volume : Measure (Euclidean r)) t) := by
  obtain ⟨a,ha,hu⟩ := image_le_linear_area_add_error A hε
  obtain ⟨b,hb,hl⟩ := linear_area_le_image_add_error A hε
  have hcont : ContinuousAt (fun B : (Euclidean r) →L[ℝ] (Euclidean N) => B.toLinearMap.normDet) A :=
    continuous_normDet.continuousAt
  obtain ⟨c,hc,hclose⟩ := Metric.continuousAt_iff.mp hcont
    (ε:ℝ) (show (0:ℝ)<ε from hε)
  let d : ℝ≥0 := ⟨c/2,(half_pos hc).le⟩
  refine ⟨min a (min b d),lt_min ha (lt_min hb (half_pos hc)),?_,?_,?_⟩
  · intro B hB
    apply le_of_lt
    change dist B.toLinearMap.normDet A.toLinearMap.normDet < ε
    apply hclose
    rw [dist_eq_norm]
    have hd : min a (min b d) ≤ d := (min_le_right a (min b d)).trans (min_le_right b d)
    have hd' : ((min a (min b d) : ℝ≥0) : ℝ) ≤ c/2 := hd
    exact hB.trans_lt (hd'.trans_lt (half_lt_self hc))
  · intro t g hg
    exact hu t g (hg.mono_num (min_le_left _ _))
  · intro t g hg
    exact hl t g (hg.mono_num ((min_le_right _ _).trans (min_le_left _ _)))

theorem measurable_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) : MeasurableSet (f '' s) :=
  hs.image_of_continuousOn_injOn
    ((show DifferentiableOn ℝ f s from fun x hx => (hf' x hx).differentiableWithinAt).continuousOn) hf

theorem area_image_le_lintegral_aux1 (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {ε : ℝ≥0} (εpos : 0 < ε) :
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) ≤ (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) + 2 * ε * (volume : Measure (Euclidean r)) s := by
  have data := fun A : (Euclidean r) →L[ℝ] (Euclidean N) => local_area_data A εpos
  choose δ hδ using data
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, -⟩ :
    ∃ (t : ℕ → Set (Euclidean r)) (A : ℕ → (Euclidean r) →L[ℝ] (Euclidean N)),
      Pairwise (Disjoint on t) ∧
        (∀ n : ℕ, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n : ℕ, t n) ∧
            (∀ n : ℕ, ApproximatesLinearOn f (A n) (s ∩ t n) (δ (A n))) ∧
              (s.Nonempty → ∀ n, ∃ y ∈ s, A n = f' y) :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ fun A => (hδ A).1.ne'
  calc
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) ≤ (euclideanHausdorffMeasure r : Measure (Euclidean N)) (⋃ n, f '' (s ∩ t n)) := by
      apply measure_mono
      rw [← image_iUnion, ← inter_iUnion]
      exact Set.image_mono (subset_inter Subset.rfl t_cover)
    _ ≤ ∑' n, (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' (s ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ENNReal.ofReal (A n).toLinearMap.normDet + ε) * (volume : Measure (Euclidean r)) (s ∩ t n) := by
      apply ENNReal.tsum_le_tsum fun n => ?_
      apply (hδ (A n)).2.2.1
      exact ht n
    _ = ∑' n, ∫⁻ _ in s ∩ t n, ENNReal.ofReal (A n).toLinearMap.normDet + ε ∂(volume : Measure (Euclidean r)) := by
      simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter]
    _ ≤ ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂(volume : Measure (Euclidean r)) := by
      apply ENNReal.tsum_le_tsum fun n => ?_
      apply lintegral_mono_ae
      filter_upwards [norm_fderiv_sub_le (volume : Measure (Euclidean r)) (ht n) (hs.inter (t_meas n)) f' fun x hx =>
          (hf' x hx.1).mono inter_subset_left]
      intro x hx
      have hclose := (hδ (A n)).2.1 (f' x) hx
      have I : (A n).toLinearMap.normDet ≤ (f' x).toLinearMap.normDet + ε := by
        have hh := (abs_le.mp hclose).1
        linarith
      calc
        ENNReal.ofReal (A n).toLinearMap.normDet + ε ≤ ENNReal.ofReal ((f' x).toLinearMap.normDet + ε) + ε := by gcongr
        _ = ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε := by
          simp only [ENNReal.ofReal_add, LinearMap.normDet_nonneg, two_mul, add_assoc, NNReal.zero_le_coe,
            ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ x in ⋃ n, s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂(volume : Measure (Euclidean r)) := by
      have M : ∀ n : ℕ, MeasurableSet (s ∩ t n) := fun n => hs.inter (t_meas n)
      rw [lintegral_iUnion M]
      exact pairwise_disjoint_mono t_disj fun n => inter_subset_right
    _ = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂(volume : Measure (Euclidean r)) := by
      rw [← inter_iUnion, inter_eq_self_of_subset_left t_cover]
    _ = (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) + 2 * ε * (volume : Measure (Euclidean r)) s := by
      simp only [lintegral_add_right' _ aemeasurable_const, setLIntegral_const]

theorem area_image_le_lintegral_aux2 (hs : MeasurableSet s) (h's : (volume : Measure (Euclidean r)) s ≠ ∞)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
  -- We just need to let the error tend to `0` in the previous lemma.
  have :
    Tendsto (fun ε : ℝ≥0 => (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) + 2 * ε * (volume : Measure (Euclidean r)) s) (𝓝[>] 0)
      (𝓝 ((∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) + 2 * (0 : ℝ≥0) * (volume : Measure (Euclidean r)) s)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    refine tendsto_const_nhds.add ?_
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr h's)
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 tendsto_id) (Or.inr ENNReal.coe_ne_top)
  simp only [add_zero, zero_mul, mul_zero, ENNReal.coe_zero] at this
  apply ge_of_tendsto this
  filter_upwards [self_mem_nhdsWithin]
  intro ε εpos
  rw [mem_Ioi] at εpos
  exact area_image_le_lintegral_aux1 hs hf' εpos

theorem area_image_le_lintegral (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
  /- We already know the result for finite-measure sets. We cover `s` by finite-measure sets using
    `spanningSets (volume : Measure (Euclidean r))`, and apply the previous result to each of these parts. -/
  let u n := disjointed (spanningSets (volume : Measure (Euclidean r))) n
  have u_meas : ∀ n, MeasurableSet (u n) := by
    intro n
    apply MeasurableSet.disjointed fun i => ?_
    exact measurableSet_spanningSets (volume : Measure (Euclidean r)) i
  have A : s = ⋃ n, s ∩ u n := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  calc
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) ≤ ∑' n, (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' (s ∩ u n)) := by
      conv_lhs => rw [A, image_iUnion]
      exact measure_iUnion_le _
    _ ≤ ∑' n, ∫⁻ x in s ∩ u n, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
      apply ENNReal.tsum_le_tsum fun n => ?_
      apply
        area_image_le_lintegral_aux2 (hs.inter (u_meas n)) _ fun x hx =>
          (hf' x hx.1).mono inter_subset_left
      have : (volume : Measure (Euclidean r)) (u n) < ∞ :=
        lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top (volume : Measure (Euclidean r)) n)
      exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) this)
    _ = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
      conv_rhs => rw [A]
      rw [lintegral_iUnion]
      · intro n; exact hs.inter (u_meas n)
      · exact pairwise_disjoint_mono (disjoint_disjointed _) fun n => inter_subset_right

theorem area_lintegral_le_image_aux1 (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) {ε : ℝ≥0} (εpos : 0 < ε) :
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) ≤ (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) + 2 * ε * (volume : Measure (Euclidean r)) s := by
  have data := fun A : (Euclidean r) →L[ℝ] (Euclidean N) => local_area_data A εpos
  choose δ hδ using data
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, -⟩ :
    ∃ (t : ℕ → Set (Euclidean r)) (A : ℕ → (Euclidean r) →L[ℝ] (Euclidean N)),
      Pairwise (Disjoint on t) ∧
        (∀ n : ℕ, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n : ℕ, t n) ∧
            (∀ n : ℕ, ApproximatesLinearOn f (A n) (s ∩ t n) (δ (A n))) ∧
              (s.Nonempty → ∀ n, ∃ y ∈ s, A n = f' y) :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ fun A => (hδ A).1.ne'
  have s_eq : s = ⋃ n, s ∩ t n := by
    rw [← inter_iUnion]
    exact Subset.antisymm (subset_inter Subset.rfl t_cover) inter_subset_left
  calc
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) =
        ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
      conv_lhs => rw [s_eq]
      rw [lintegral_iUnion]
      · exact fun n => hs.inter (t_meas n)
      · exact pairwise_disjoint_mono t_disj fun n => inter_subset_right
    _ ≤ ∑' n, ∫⁻ _ in s ∩ t n, ENNReal.ofReal (A n).toLinearMap.normDet + ε ∂(volume : Measure (Euclidean r)) := by
      apply ENNReal.tsum_le_tsum fun n => ?_
      apply lintegral_mono_ae
      filter_upwards [norm_fderiv_sub_le (volume : Measure (Euclidean r)) (ht n) (hs.inter (t_meas n)) f' fun x hx =>
          (hf' x hx.1).mono inter_subset_left]
      intro x hx
      have hclose := (hδ (A n)).2.1 (f' x) hx
      have I : (f' x).toLinearMap.normDet ≤ (A n).toLinearMap.normDet + ε := by
        have hh := (abs_le.mp hclose).2
        linarith
      calc
        ENNReal.ofReal (f' x).toLinearMap.normDet ≤ ENNReal.ofReal ((A n).toLinearMap.normDet + ε) :=
          ENNReal.ofReal_le_ofReal I
        _ = ENNReal.ofReal (A n).toLinearMap.normDet + ε := by
          simp only [ENNReal.ofReal_add, LinearMap.normDet_nonneg, NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    _ = ∑' n, (ENNReal.ofReal (A n).toLinearMap.normDet * (volume : Measure (Euclidean r)) (s ∩ t n) + ε * (volume : Measure (Euclidean r)) (s ∩ t n)) := by
      simp only [setLIntegral_const, lintegral_add_right _ measurable_const]
    _ ≤ ∑' n, ((euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' (s ∩ t n)) + ε * (volume : Measure (Euclidean r)) (s ∩ t n) + ε * (volume : Measure (Euclidean r)) (s ∩ t n)) := by
      gcongr
      exact (hδ (A _)).2.2.2 _ _ (ht _)
    _ = (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) + 2 * ε * (volume : Measure (Euclidean r)) s := by
      conv_rhs => rw [s_eq]
      rw [image_iUnion, measure_iUnion]; rotate_left
      · intro i j hij
        apply Disjoint.image _ hf inter_subset_left inter_subset_left
        exact Disjoint.mono inter_subset_right inter_subset_right (t_disj hij)
      · intro i
        exact
          measurable_image (hs.inter (t_meas i))
            (fun x hx => (hf' x hx.1).mono inter_subset_left)
            (hf.mono inter_subset_left)
      rw [measure_iUnion]; rotate_left
      · exact pairwise_disjoint_mono t_disj fun i => inter_subset_right
      · exact fun i => hs.inter (t_meas i)
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      congr 1
      ext1 i
      rw [mul_assoc, two_mul, add_assoc]

theorem area_lintegral_le_image_aux2 (hs : MeasurableSet s) (h's : (volume : Measure (Euclidean r)) s ≠ ∞)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) ≤ (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) := by
  -- We just need to let the error tend to `0` in the previous lemma.
  have :
    Tendsto (fun ε : ℝ≥0 => (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) + 2 * ε * (volume : Measure (Euclidean r)) s) (𝓝[>] 0)
      (𝓝 ((euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) + 2 * (0 : ℝ≥0) * (volume : Measure (Euclidean r)) s)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    refine tendsto_const_nhds.add ?_
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr h's)
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 tendsto_id) (Or.inr ENNReal.coe_ne_top)
  simp only [add_zero, zero_mul, mul_zero, ENNReal.coe_zero] at this
  apply ge_of_tendsto this
  filter_upwards [self_mem_nhdsWithin]
  intro ε εpos
  rw [mem_Ioi] at εpos
  exact area_lintegral_le_image_aux1 hs hf' hf εpos

theorem area_lintegral_le_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) ≤ (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) := by
  /- We already know the result for finite-measure sets. We cover `s` by finite-measure sets using
    `spanningSets (volume : Measure (Euclidean r))`, and apply the previous result to each of these parts. -/
  let u n := disjointed (spanningSets (volume : Measure (Euclidean r))) n
  have u_meas : ∀ n, MeasurableSet (u n) := by
    intro n
    apply MeasurableSet.disjointed fun i => ?_
    exact measurableSet_spanningSets (volume : Measure (Euclidean r)) i
  have A : s = ⋃ n, s ∩ u n := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  calc
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r))) =
        ∑' n, ∫⁻ x in s ∩ u n, ENNReal.ofReal (f' x).toLinearMap.normDet ∂(volume : Measure (Euclidean r)) := by
      conv_lhs => rw [A]
      rw [lintegral_iUnion]
      · intro n; exact hs.inter (u_meas n)
      · exact pairwise_disjoint_mono (disjoint_disjointed _) fun n => inter_subset_right
    _ ≤ ∑' n, (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' (s ∩ u n)) := by
      apply ENNReal.tsum_le_tsum fun n => ?_
      apply
        area_lintegral_le_image_aux2 (hs.inter (u_meas n)) _
          (fun x hx => (hf' x hx.1).mono inter_subset_left) (hf.mono inter_subset_left)
      have : (volume : Measure (Euclidean r)) (u n) < ∞ :=
        lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top (volume : Measure (Euclidean r)) n)
      exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) this)
    _ = (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) := by
      conv_rhs => rw [A, image_iUnion]
      rw [measure_iUnion]
      · intro i j hij
        apply Disjoint.image _ hf inter_subset_left inter_subset_left
        exact
          Disjoint.mono inter_subset_right inter_subset_right
            (disjoint_disjointed _ hij)
      · intro i
        exact
          measurable_image (hs.inter (u_meas i))
            (fun x hx => (hf' x hx.1).mono inter_subset_left)
            (hf.mono inter_subset_left)

/- Change of variable formula for differentiable functions, set version: if a function `f` is
injective and differentiable on a measurable set `s`, then the measure of `f '' s` is given by the
integral of `(f' x).toLinearMap.normDet` on `s`.
Note that the measurability of `f '' s` is given by `measurable_image`. -/

/-- The injective area formula, proved without project-specific external axioms. -/
theorem euclidean_area_formula (f : (Euclidean r) → (Euclidean N)) (hf : Differentiable ℝ f)
    (s : Set (Euclidean r)) (hs : MeasurableSet s) (hinj : InjOn f s) :
    (euclideanHausdorffMeasure r : Measure (Euclidean N)) (f '' s) = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x :=
    fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt
  exact le_antisymm (area_image_le_lintegral hs hd)
    (area_lintegral_le_image hs hd hinj)

end MultilinearRotationalCurvature.AreaFormula
