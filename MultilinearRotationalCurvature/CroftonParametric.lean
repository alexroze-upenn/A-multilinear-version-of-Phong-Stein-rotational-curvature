/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.CroftonRegularArea
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Joint Borel measurability of regular-fiber counts for C¹ families. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace MultilinearRotationalCurvature.Crofton

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_ne_zero_iff_injective (L : E →L[ℝ] E) :
    L.det ≠ 0 ↔ Function.Injective L := by
  constructor
  · intro h
    have hu := (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
    exact ((Module.End.isUnit_iff _).mp hu).1
  · intro hi
    have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    exact isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mp
      ((Module.End.isUnit_iff _).mpr hb))
end Linear

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]

def augmentedMap (F : A × X → X) : A × X → A × X := fun p => (p.1, F p)

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] in
theorem augmentedMap_contDiff (F : A × X → X) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (augmentedMap F) := contDiff_fst.prodMk hF

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X] in
/-- The augmented-map derivative is nonsingular exactly when the derivative
in the fiber variable is nonsingular. No regularity in the parameter is
silently substituted for regularity in the fiber. -/
theorem regular_augmented_iff_at (F : A × X → X) (a : A) (x : X)
    (hF : ContDiffAt ℝ 1 F (a,x)) :
    (a,x) ∈ regularPoints (augmentedMap F) ↔ x ∈ regularPoints (fun z => F (a,z)) := by
  let T := fderiv ℝ (augmentedMap F) (a,x)
  let Q := fderiv ℝ (fun z => F (a,z)) x
  have hF' := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hT : T = (ContinuousLinearMap.fst ℝ A X).prod (fderiv ℝ F (a,x)) :=
    ((ContinuousLinearMap.fst ℝ A X).hasFDerivAt.prodMk hF').fderiv
  have hQ : Q = (fderiv ℝ F (a,x)).comp (ContinuousLinearMap.inr ℝ A X) := by
    exact (hF'.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))).fderiv
  have ht (v : A × X) : (T v).1 = v.1 := by rw [hT]; rfl
  have hq (v : X) : (T (0,v)).2 = Q v := by rw [hT, hQ]; rfl
  change T.det ≠ 0 ↔ Q.det ≠ 0
  rw [det_ne_zero_iff_injective, det_ne_zero_iff_injective]
  constructor
  · intro hi v w hvw
    have he : T (0,v) = T (0,w) := Prod.ext (by rw [ht,ht]) (by rw [hq,hq]; exact hvw)
    exact congrArg Prod.snd (hi he)
  · intro hi v w hvw
    have h1 : v.1 = w.1 := by simpa only [ht] using congrArg Prod.fst hvw
    have hv : v - w = (0, v.2 - w.2) := by ext <;> simp [h1]
    have hz : T (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hzero : Q (v.2 - w.2) = 0 := by rw [← hq, ← hv, hz]; rfl
    have h2 : v.2 = w.2 := sub_eq_zero.mp (hi (by simpa using hzero))
    exact Prod.ext h1 h2

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X] in
theorem regular_augmented_iff (F : A × X → X) (hF : ContDiff ℝ 1 F) (a : A) (x : X) :
    (a,x) ∈ regularPoints (augmentedMap F) ↔ x ∈ regularPoints (fun z => F (a,z)) :=
  regular_augmented_iff_at F a x hF.contDiffAt

/-- Regular preimages in a Borel family of source domains. -/
def parameterFiberCount (F : A × X → X) (s : Set (A × X)) (p : A × X) : ℝ≥0∞ :=
  ({x | (p.1,x) ∈ s ∧ x ∈ regularPoints (fun z => F (p.1,z)) ∧ F (p.1,x) = p.2}).encard.toENNReal

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X] in
theorem parameterFiberCount_eq_augmented_of_contDiffAt (F : A × X → X)
    (s : Set (A × X)) (hF : ∀ p ∈ s, ContDiffAt ℝ 1 F p) (a : A) (y : X) :
    parameterFiberCount F s (a,y) = regularFiberCount (augmentedMap F) s (a,y) := by
  let B : Set X := {x | (a,x) ∈ s ∧ x ∈ regularPoints (fun z => F (a,z)) ∧ F (a,x) = y}
  have hi : Function.Injective (fun x : X => (a,x)) := fun _ _ h => congrArg Prod.snd h
  have he : (fun x : X => (a,x)) '' B =
      {p : A × X | p ∈ s ∩ regularPoints (augmentedMap F) ∧ augmentedMap F p = (a,y)} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨hx.1, (regular_augmented_iff_at F a x (hF (a,x) hx.1)).mpr hx.2.1⟩, Prod.ext rfl hx.2.2⟩
    · intro hp
      have ha : p.1 = a := congrArg Prod.fst hp.2
      refine ⟨p.2, ?_, Prod.ext ha.symm rfl⟩
      have hh : p = (a,p.2) := Prod.ext ha rfl
      rw [hh] at hp
      exact ⟨hp.1.1, (regular_augmented_iff_at F a p.2 (hF (a,p.2) hp.1.1)).mp hp.1.2,
        congrArg Prod.snd hp.2⟩
  have hc := hi.encard_image B
  rw [he] at hc
  exact congrArg ENat.toENNReal hc.symm

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X] in
theorem parameterFiberCount_eq_augmented (F : A × X → X) (hF : ContDiff ℝ 1 F)
    (s : Set (A × X)) (a : A) (y : X) :
    parameterFiberCount F s (a,y) = regularFiberCount (augmentedMap F) s (a,y) :=
  parameterFiberCount_eq_augmented_of_contDiffAt F s (fun _ _ => hF.contDiffAt) a y

/-- Joint measurability in both the parameter and the target value. This is
stronger than measurability of the count separately for each fixed parameter. -/
theorem measurable_parameterFiberCount (F : A × X → X) (hF : ContDiff ℝ 1 F)
    (s : Set (A × X)) (hs : MeasurableSet s) : Measurable (parameterFiberCount F s) := by
  have he : parameterFiberCount F s = regularFiberCount (augmentedMap F) s := by
    funext p
    exact parameterFiberCount_eq_augmented F hF s p.1 p.2
  rw [he]
  exact measurable_regularFiberCount (augmentedMap F) (augmentedMap_contDiff F hF) s hs

/-- Joint measurability for a family defined on an open chart domain. -/
theorem measurable_parameterFiberCount_on_open (F : A × X → X) (U : Set (A × X))
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (s : Set (A × X))
    (hs : MeasurableSet s) (hsub : s ⊆ U) : Measurable (parameterFiberCount F s) := by
  have he : parameterFiberCount F s = regularFiberCount (augmentedMap F) s := by
    funext p
    exact parameterFiberCount_eq_augmented_of_contDiffAt F s
      (fun z hz => hF.contDiffAt (hU.mem_nhds (hsub hz))) p.1 p.2
  rw [he]
  exact measurable_regularFiberCount_on_open (augmentedMap F) U hU
    (contDiff_fst.contDiffOn.prodMk hF) s hs hsub

end MultilinearRotationalCurvature.Crofton
