/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonNormalization
import MultilinearRotationalCurvature.CroftonSurfaceArea

/-! Assembly of the exact Crofton probability identity from chart averages. -/
noncomputable section
open Module MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Function
namespace MultilinearRotationalCurvature.Crofton
open ManifoldGraph
variable {N q m : ℕ}

theorem regular_level_probability_average (hdim : q+m=N) (F : Space N → Space q)
    (hF : ContDiff ℝ 1 F) (s : Set (Space N)) (hs : MeasurableSet s)
    (hsub : s ⊆ regularZeroSet F) (hball : s ⊆ Metric.ball 0 1) (κ : ℝ)
    (havg : ∀ x ∈ regularZeroSet F,
      (∫⁻ A, ENNReal.ofReal (tangentJacobian F (matrixMap N m A) x)
        ∂ballProbability (Fin m × Fin N)) = ENNReal.ofReal κ) :
    Measurable (fun p : CroftonParameters N m => surfaceFiberCount F p.1 s p.2) ∧
    (∫⁻ p : CroftonParameters N m, surfaceFiberCount F p.1 s p.2 ∂sliceProbability N m) =
      ((offsetMass m)⁻¹ * ENNReal.ofReal κ) * Measure.euclideanHausdorffMeasure m s := by
  classical
  by_cases he : s = ∅
  · subst s
    have hz : (fun p : CroftonParameters N m => surfaceFiberCount F p.1 ∅ p.2) = fun _ => 0 := by
      funext p
      simp [surfaceFiberCount,surfaceFiber]
    constructor
    · rw [hz]; exact measurable_const
    · simp [hz]
  have hne := Set.nonempty_iff_ne_empty.mpr he
  choose C hC using (fun x : s => exists_regular_chart hdim F hF x.1 (hsub x.2))
  obtain ⟨T,hTc,hcover⟩ := isOpen_iUnion_countable (fun x : s => (C x).ambient)
    (fun x => (C x).ambient_open)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have hh : x ∈ ⋃ a : s, (C a).ambient := mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,_⟩ := mem_iUnion.mp ha
    exact ⟨a,haT⟩
  obtain ⟨e,he⟩ := hTc.exists_eq_range hTne
  let c : ℕ → RegularChart F m := fun i => C (e i)
  have hscov : s ⊆ ⋃ i, (c i).ambient := by
    intro x hx
    have hh : x ∈ ⋃ a : s, (C a).ambient := mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
    rw [← hcover] at hh
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    obtain ⟨haT,haO⟩ := mem_iUnion.mp ha
    rw [he] at haT
    obtain ⟨i,rfl⟩ := haT
    exact mem_iUnion.mpr ⟨i,haO⟩
  let v : ℕ → Set (Space N) := disjointed (fun i => (c i).ambient)
  let t : ℕ → Set (Space N) := fun i => s ∩ v i
  have hv (i) : MeasurableSet (v i) :=
    MeasurableSet.disjointed (fun j => (c j).ambient_open.measurableSet) i
  have ht (i) : MeasurableSet (t i) := hs.inter (hv i)
  have hd : Pairwise (Disjoint on t) :=
    pairwise_disjoint_mono (disjoint_disjointed _) (fun i => inter_subset_right)
  have hst : s = ⋃ i, t i := by
    rw [show (⋃ i, t i) = s ∩ ⋃ i, v i from (inter_iUnion s v).symm]
    rw [show (⋃ i, v i) = ⋃ i, (c i).ambient from iUnion_disjointed]
    exact (inter_eq_self_of_subset_left hscov).symm
  have hsubt (i) : t i ⊆ regularZeroSet F ∩ (c i).ambient :=
    fun x hx => ⟨hsub hx.1,disjointed_subset (fun j => (c j).ambient) i hx.2⟩
  have hm (i) := measurable_chart_surface_count hdim F hF (c i) (t i) (ht i) (hsubt i)
  have hp (i) := chart_probability_average hdim F hF (c i) (t i) (ht i) (hsubt i)
    (fun x hx => hball hx.1) κ havg
  have hcount : (fun p : CroftonParameters N m => surfaceFiberCount F p.1 s p.2) =
      fun p => ∑' i, surfaceFiberCount F p.1 (t i) p.2 := by
    funext p
    rw [hst]
    exact surfaceFiberCount_iUnion F p.1 t hd p.2
  refine ⟨?_,?_⟩
  · rw [hcount]
    exact Measurable.tsum hm
  · rw [hcount,lintegral_tsum (fun i => (hm i).aemeasurable)]
    simp_rw [hp]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [hst]
    exact (measure_iUnion hd ht).symm

/-- Crofton for every C¹ regular level set in the unit ball, with the exact
probability-measure interface formerly assumed by the project. -/
theorem crofton_regular_level_unitBall (N m : ℕ) (hm : m ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∃ μ : Measure (CroftonParameters N m),
      μ Set.univ = 1 ∧
      ∀ (F : Space N → Space (N-m)), ContDiff ℝ 1 F →
        Measure.euclideanHausdorffMeasure m (regularZeroSet F ∩ Metric.ball 0 1) =
          ENNReal.ofReal C * ∫⁻ p, (transverseSlice F p).encard.toENNReal ∂μ := by
  obtain ⟨κ,hκ,havg⟩ := exists_tangent_average_constant N m
  let α : ℝ≥0∞ := (offsetMass m)⁻¹ * ENNReal.ofReal κ
  have ha0 : α ≠ 0 := ne_of_gt (ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr (offsetMass_lt_top m).ne) (ENNReal.ofReal_pos.mpr hκ).ne')
  have hat : α ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (offsetMass_pos m).ne') ENNReal.ofReal_ne_top
  have hi0 : α⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hat
  have hit : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  refine ⟨(α⁻¹).toReal,ENNReal.toReal_pos hi0 hit,sliceProbability N m,measure_univ,?_⟩
  intro F hF
  obtain ⟨_,hI⟩ := regular_level_probability_average (Nat.sub_add_cancel hm) F hF
    (regularZeroSet F ∩ Metric.ball 0 1)
    ((regular_zero_measurable F hF).inter measurableSet_ball) inter_subset_left inter_subset_right
    κ (fun x hx => (havg (N-m) F (Nat.sub_add_cancel hm) x hx).1)
  have he : (fun p : CroftonParameters N m => (transverseSlice F p).encard.toENNReal) =
      fun p => surfaceFiberCount F p.1 (regularZeroSet F ∩ Metric.ball 0 1) p.2 := by
    funext p
    rw [transverseSlice_eq_surfaceFiber F hF p.1 p.2]
    rfl
  rw [he,ENNReal.ofReal_toReal hit,hI]
  change _ = α⁻¹ * (α * _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel ha0 hat,one_mul]

end MultilinearRotationalCurvature.Crofton
