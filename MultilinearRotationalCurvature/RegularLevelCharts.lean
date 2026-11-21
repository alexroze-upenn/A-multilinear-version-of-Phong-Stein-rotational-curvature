/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.RegularLevelDefs
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Local C¹ parametrizations of regular level sets, constructed by the
implicit function theorem. No manifold area formula is assumed. -/
noncomputable section
open Module Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace MultilinearRotationalCurvature
namespace ManifoldGraph
variable {N q m : ℕ}

structure RegularChart (P : Space N → Space q) (m : ℕ) where
  domain : Set (Space m)
  ambient : Set (Space N)
  toFun : Space m → Space N
  domain_open : IsOpen domain
  ambient_open : IsOpen ambient
  smooth : ContDiffOn ℝ 1 toFun domain
  injOn : InjOn toFun domain
  image_eq : toFun '' domain = regularZeroSet P ∩ ambient
  immersion : ∀ u ∈ domain, Function.Injective (fderiv ℝ toFun u)

theorem regular_rank_open (P : Space N → Space q) (hP : ContDiff ℝ 1 P) :
    IsOpen {x | Function.Surjective (fderiv ℝ P x)} := by
  have he (L : Space N →L[ℝ] Space q) :
      Function.Surjective L ↔ (q:Cardinal) ≤ L.toLinearMap.rank := by
    have hn : Function.Surjective L ↔ q ≤ finrank ℝ L.range := by
      constructor
      · intro h
        rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_euclideanSpace_fin]
      · intro h
        apply LinearMap.range_eq_top.mp
        apply Submodule.eq_top_of_finrank_eq
        apply le_antisymm (Submodule.finrank_le _)
        simpa only [finrank_euclideanSpace_fin] using h
    rw [hn]
    change q ≤ finrank ℝ L.range ↔ (q:Cardinal) ≤ Module.rank ℝ L.range
    rw [← Module.finrank_eq_rank]
    exact_mod_cast Iff.rfl
  have ho : IsOpen {L : Space N →L[ℝ] Space q | Function.Surjective L} := by
    convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Space N) (F := Space q) q using 1
    ext L
    exact he L
  exact ho.preimage (hP.continuous_fderiv (by norm_num))

theorem regular_zero_measurable (P : Space N → Space q) (hP : ContDiff ℝ 1 P) :
    MeasurableSet (regularZeroSet P) :=
  (isClosed_eq hP.continuous continuous_const).measurableSet.inter
    (regular_rank_open P hP).measurableSet

/-- Every regular point has an open ambient neighborhood represented by a
C¹ injective parametrization from an open subset of R^m. -/
theorem exists_regular_chart (hdim : q+m=N) (P : Space N → Space q)
    (hP : ContDiff ℝ 1 P) (x : Space N) (hx : x ∈ regularZeroSet P) :
    ∃ c : RegularChart P m, x ∈ c.ambient := by
  let L := fderiv ℝ P x
  let K := L.ker
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hx.2
  have hk : K.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  have hf : HasStrictFDerivAt P L x := hP.contDiffAt.hasStrictFDerivAt (by norm_num)
  let d := hf.implicitFunctionDataOfComplemented P L hr hk
  let e := d.toOpenPartialHomeomorph
  have hkm : finrank ℝ K = m := tangent_dimension hdim P x hx
  let b : OrthonormalBasis (Fin m) ℝ K := by
    rw [← hkm]
    exact stdOrthonormalBasis ℝ K
  let eK : Space m ≃ₗᵢ[ℝ] K := b.repr.symm
  let φ : Space m → Space N := fun t => e.symm (0,eK t)
  have hxs : x ∈ e.source := d.pt_mem_toOpenPartialHomeomorph_source
  have hbase : e x = (0,0) := by
    change (P x,Classical.choose hk (x-x)) = (0,0)
    simp [hx.1]
  have htarget : ((0:Space q),(0:K)) ∈ e.target := by
    rw [← hbase]
    exact e.map_source hxs
  have hright : ContDiff ℝ 1 d.rightFun := by
    change ContDiff ℝ 1 (fun y => Classical.choose hk (y-x))
    fun_prop
  have himp := ImplicitFunctionData.contDiffAt_implicitFunction (φ := d)
    (show ContDiffAt ℝ 1 d.leftFun x from hP.contDiffAt) hright.contDiffAt (by norm_num)
  change ContDiffAt ℝ 1 e.symm (e x) at himp
  rw [hbase] at himp
  have hφ : ContDiffAt ℝ 1 φ 0 := by
    have hc : ContDiffAt ℝ 1 (fun t : Space m => ((0:Space q),eK t)) 0 := by fun_prop
    have hh : ContDiffAt ℝ 1 e.symm ((0:Space q),eK (0:Space m)) := by
      simpa only [map_zero] using himp
    exact hh.comp (f := fun t : Space m => ((0:Space q),eK t)) 0 hc
  have hφ0 : φ 0 = x := by
    change e.symm (0,eK 0) = x
    rw [map_zero,← hbase]
    exact e.left_inv hxs
  obtain ⟨V,hV,hφV⟩ := hφ.contDiffOn le_rfl (by simp)
  have ht : ∀ᶠ t : Space m in 𝓝 0, ((0:Space q),eK t) ∈ e.target := by
    have hc : Continuous (fun t : Space m => ((0:Space q),eK t)) := by fun_prop
    have hb : ((0:Space q),eK (0:Space m)) ∈ e.target := by simpa only [map_zero] using htarget
    exact hc.continuousAt.eventually (e.open_target.mem_nhds hb)
  have hrank : ∀ᶠ t : Space m in 𝓝 0, Function.Surjective (fderiv ℝ P (φ t)) := by
    have hb : φ 0 ∈ {y | Function.Surjective (fderiv ℝ P y)} := by rw [hφ0]; exact hx.2
    exact hφ.continuousAt.eventually ((regular_rank_open P hP).mem_nhds hb)
  have hall : V ∩ {t | Function.Surjective (fderiv ℝ P (φ t))} ∩
      {t | ((0:Space q),eK t) ∈ e.target} ∈ 𝓝 (0:Space m) :=
    inter_mem (inter_mem hV hrank) ht
  obtain ⟨W,hWsub,hW,h0W⟩ := mem_nhds_iff.mp hall
  let coord : Space N → Space m := fun y => eK.symm (e y).2
  let O : Set (Space N) := e.source ∩ coord ⁻¹' W
  have hecont : Continuous e := by
    change Continuous (fun y => (P y,d.rightFun y))
    exact hP.continuous.prodMk hright.continuous
  have hcoord : Continuous coord := eK.symm.continuous.comp hecont.snd
  have hO : IsOpen O := e.open_source.inter (hW.preimage hcoord)
  have hmap (t : Space m) (htW : t ∈ W) :
      φ t ∈ regularZeroSet P ∧ φ t ∈ e.source ∧ coord (φ t) = t := by
    have htT := (hWsub htW).2
    have heφ : e (φ t) = (0,eK t) := e.right_inv htT
    have hz : P (φ t) = 0 := congrArg Prod.fst heφ
    refine ⟨⟨hz,(hWsub htW).1.2⟩,e.symm.map_source htT,?_⟩
    change eK.symm (e (φ t)).2 = t
    rw [heφ]
    exact eK.symm_apply_apply t
  have himage : φ '' W = regularZeroSet P ∩ O := by
    ext y
    constructor
    · rintro ⟨t,htW,rfl⟩
      have hh := hmap t htW
      refine ⟨hh.1,hh.2.1,?_⟩
      change coord (φ t) ∈ W
      rw [hh.2.2]
      exact htW
    · rintro ⟨hy,hyO⟩
      refine ⟨coord y,hyO.2,?_⟩
      change e.symm (0,eK (eK.symm (e y).2)) = y
      rw [eK.apply_symm_apply]
      have hepair : ((0:Space q),(e y).2) = e y := by
        apply Prod.ext
        · exact hy.1.symm
        · rfl
      rw [hepair]
      exact e.left_inv hyO.1
  have hi : InjOn φ W := by
    intro a ha b hb hab
    rw [← (hmap a ha).2.2,← (hmap b hb).2.2,hab]
  have himm (u : Space m) (hu : u ∈ W) : Function.Injective (fderiv ℝ φ u) := by
    have hcoordDiff : ContDiff ℝ 1 coord := by
      change ContDiff ℝ 1 (fun y => eK.symm (d.rightFun y))
      exact eK.symm.toContinuousLinearMap.contDiff.comp hright
    have hφu : DifferentiableAt ℝ φ u :=
      ((hφV.mono (fun t htW => (hWsub htW).1.1) u hu).differentiableWithinAt
        (by norm_num)).differentiableAt (hW.mem_nhds hu)
    have he : (fun t => coord (φ t)) =ᶠ[𝓝 u] (fun t => t) :=
      (hW.eventually_mem hu).mono (fun t htW => (hmap t htW).2.2)
    have hd' := he.fderiv_eq (𝕜 := ℝ)
    have hc := ((hcoordDiff.differentiable (by norm_num) (φ u)).hasFDerivAt.comp u
      hφu.hasFDerivAt).fderiv
    change fderiv ℝ (fun t => coord (φ t)) u = _ at hc
    have hid : fderiv ℝ (fun t : Space m => t) u = ContinuousLinearMap.id ℝ (Space m) :=
      (hasFDerivAt_id u).fderiv
    rw [hc, hid] at hd'
    intro a b hab
    have ha := congrArg (fun T : Space m →L[ℝ] Space m => T a) hd'
    have hb := congrArg (fun T : Space m →L[ℝ] Space m => T b) hd'
    change (fderiv ℝ coord (φ u)) ((fderiv ℝ φ u) a) = a at ha
    change (fderiv ℝ coord (φ u)) ((fderiv ℝ φ u) b) = b at hb
    rw [hab] at ha
    exact ha.symm.trans hb
  have hxO : x ∈ O := by
    refine ⟨hxs,?_⟩
    change eK.symm (e x).2 ∈ W
    rw [hbase]
    simpa only [map_zero] using h0W
  exact ⟨⟨W,O,φ,hW,hO,hφV.mono (fun t htW => (hWsub htW).1.1),hi,himage,himm⟩,hxO⟩

end ManifoldGraph
end MultilinearRotationalCurvature
