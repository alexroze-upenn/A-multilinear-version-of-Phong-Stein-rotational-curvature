/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonRegularCharts

/-! Equal-dimensional area formula counting only regular preimages. No
injectivity, finite-fiber, finite-integral, or Sard theorem hypothesis is used. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace MultilinearRotationalCurvature.Crofton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Borel counting function of regular preimages in a Borel domain. -/
def regularFiberCount (f : E → E) (s : Set E) := fiberCount f (s ∩ regularPoints f)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem regularFiberCount_congr_of_eventuallyEq (f g : E → E) (s : Set E)
    (h : ∀ x ∈ s, g =ᶠ[𝓝 x] f) : regularFiberCount g s = regularFiberCount f s := by
  funext y
  unfold regularFiberCount fiberCount
  congr 2
  ext x
  by_cases hx : x ∈ s
  · simp only [mem_ofPred_eq, mem_inter_iff, hx, true_and, regularPoints]
    rw [(h x hx).fderiv_eq, (h x hx).self_of_nhds]
  · simp [hx]

theorem measurable_regularFiberCount_of_contDiffAt (f : E → E) (hfm : Measurable f)
    (s : Set E) (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    Measurable (regularFiberCount f s) := by
  obtain ⟨t,ht,hd,hi,hcover⟩ := exists_regular_partition_of_contDiffAt f s hs hf
  have hsub (i) : t i ⊆ s := by
    intro x hx
    have hh : x ∈ ⋃ j, t j := mem_iUnion.mpr ⟨i,hx⟩
    rw [← hcover] at hh
    exact hh.1
  unfold regularFiberCount
  rw [hcover]
  apply measurable_fiberCount_iUnion f hfm t ht hd hi
  intro i
  apply (ht i).image_of_continuousOn_injOn _ (hi i)
  exact fun x hx => (hf x (hsub i hx)).continuousAt.continuousWithinAt

theorem measurable_regularFiberCount_on_open (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (s : Set E) (hs : MeasurableSet s) (hsub : s ⊆ U) :
    Measurable (regularFiberCount f s) := by
  classical
  let g : E → E := U.piecewise f 0
  have hgm : Measurable g :=
    hf.continuousOn.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
  have hge (x : E) (hx : x ∈ s) : g =ᶠ[𝓝 x] f :=
    (hU.eventually_mem (hsub hx)).mono (fun z hz => Set.piecewise_eq_of_mem U f 0 hz)
  rw [← regularFiberCount_congr_of_eventuallyEq f g s hge]
  apply measurable_regularFiberCount_of_contDiffAt g hgm s hs
  exact fun x hx => (hf.contDiffAt (hU.mem_nhds (hsub hx))).congr_of_eventuallyEq (hge x hx)

theorem measurable_regularFiberCount (f : E → E) (hf : ContDiff ℝ 1 f)
    (s : Set E) (hs : MeasurableSet s) : Measurable (regularFiberCount f s) := by
  obtain ⟨t, ht, hdisj, hinj, hcover⟩ := exists_regular_partition f hf s hs
  unfold regularFiberCount
  rw [hcover]
  apply measurable_fiberCount_iUnion f hf.continuous.measurable t ht hdisj hinj
  intro i
  exact (ht i).image_of_continuousOn_injOn hf.continuous.continuousOn (hinj i)

/-- Deleting the critical part does not change the Jacobian integral. -/
theorem lintegral_restrict_regular (f : E → E)
    (s : Set E) (μ : Measure E) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ x in s ∩ regularPoints f, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
  have hreg : MeasurableSet (regularPoints f) := regularPoints_measurable f
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ f x).det|
  have he : (regularPoints f).indicator J = J := by
    funext x
    by_cases hx : x ∈ regularPoints f
    · exact Set.indicator_of_mem hx J
    · have hz : (fderiv ℝ f x).det = 0 := not_ne_iff.mp hx
      simp [Set.indicator_of_notMem hx, J, hz]
  calc
    _ = ∫⁻ x in s, (regularPoints f).indicator J x ∂μ := by rw [he]
    _ = ∫⁻ x in regularPoints f, J x ∂μ.restrict s := lintegral_indicator hreg J
    _ = _ := by rw [Measure.restrict_restrict hreg, Set.inter_comm]

/-- The regular-fiber counting area formula on any Borel domain, with
possibly infinite values on either side. -/
theorem lintegral_abs_det_eq_lintegral_regularFiberCount_of_contDiffAt (f : E → E)
    (hfm : Measurable f) (s : Set E) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ y, regularFiberCount f s y ∂μ := by
  obtain ⟨t, ht, hdisj, hinj, hcover⟩ := exists_regular_partition_of_contDiffAt f s hs hf
  have hsub (i) : t i ⊆ s := by
    intro x hx
    have hh : x ∈ ⋃ j, t j := mem_iUnion.mpr ⟨i,hx⟩
    rw [← hcover] at hh
    exact hh.1
  have hdf (i) (x) (hx : x ∈ t i) : DifferentiableAt ℝ f x :=
    (hf x (hsub i hx)).differentiableAt (by norm_num)
  have hcont (i) : ContinuousOn f (t i) :=
    fun x hx => (hdf i x hx).continuousAt.continuousWithinAt
  have himage (i) : MeasurableSet (f '' t i) :=
    (ht i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i) :
      (∫⁻ x in t i, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) = μ (f '' t i) :=
    lintegral_abs_det_fderiv_eq_addHaar_image μ (ht i)
      (fun x hx => (hdf i x hx).hasFDerivAt.hasFDerivWithinAt) (hinj i)
  calc
    _ = ∫⁻ x in s ∩ regularPoints f, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ :=
      lintegral_restrict_regular f s μ
    _ = ∑' i, ∫⁻ x in t i, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
      rw [hcover]
      exact lintegral_iUnion ht hdisj _
    _ = ∑' i, μ (f '' t i) := tsum_congr hpiece
    _ = ∫⁻ y, ∑' i, (f '' t i).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
      rw [lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)]
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = _ := by
      apply lintegral_congr
      intro y
      unfold regularFiberCount
      rw [hcover]
      exact (fiberCount_iUnion f hfm t ht hdisj hinj y).symm

theorem lintegral_abs_det_eq_lintegral_regularFiberCount (f : E → E)
    (hf : ContDiff ℝ 1 f) (s : Set E) (hs : MeasurableSet s)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ y, regularFiberCount f s y ∂μ :=
  lintegral_abs_det_eq_lintegral_regularFiberCount_of_contDiffAt f hf.continuous.measurable
    s hs (fun _ _ => hf.contDiffAt) μ

/-- Open-domain form needed for implicit-function charts. No extension of
the chart is assumed to be C¹ outside its domain. -/
theorem lintegral_abs_det_eq_lintegral_regularFiberCount_on_open (f : E → E)
    (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (s : Set E) (hs : MeasurableSet s) (hsub : s ⊆ U)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ y, regularFiberCount f s y ∂μ := by
  classical
  let g : E → E := U.piecewise f 0
  have hgm : Measurable g :=
    hf.continuousOn.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
  have hge (x : E) (hx : x ∈ s) : g =ᶠ[𝓝 x] f :=
    (hU.eventually_mem (hsub hx)).mono (fun z hz => Set.piecewise_eq_of_mem U f 0 hz)
  have hgc (x : E) (hx : x ∈ s) : ContDiffAt ℝ 1 g x :=
    (hf.contDiffAt (hU.mem_nhds (hsub hx))).congr_of_eventuallyEq (hge x hx)
  have hcounts : regularFiberCount g s = regularFiberCount f s := by
    funext y
    unfold regularFiberCount fiberCount
    congr 2
    ext x
    by_cases hx : x ∈ s
    · simp only [mem_ofPred_eq, mem_inter_iff, hx, true_and, regularPoints]
      rw [(hge x hx).fderiv_eq, (hge x hx).self_of_nhds]
    · simp [hx]
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ g x).det| ∂μ := by
      apply setLIntegral_congr_fun hs
      intro x hx
      change ENNReal.ofReal |(fderiv ℝ f x).det| = ENNReal.ofReal |(fderiv ℝ g x).det|
      rw [(hge x hx).fderiv_eq]
    _ = ∫⁻ y, regularFiberCount g s y ∂μ :=
      lintegral_abs_det_eq_lintegral_regularFiberCount_of_contDiffAt g hgm s hs hgc μ
    _ = _ := by rw [hcounts]

end MultilinearRotationalCurvature.Crofton
