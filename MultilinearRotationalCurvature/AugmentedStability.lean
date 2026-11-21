/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLFinal

/-! The open full-rank condition used to persist the base-point frame. -/
noncomputable section
open scoped Topology
namespace MultilinearRotationalCurvature

theorem augmentedMap_injective_iff {n r : ℕ} (v : Space n)
    (B : Space r →L[ℝ] Space n) :
    Function.Injective (augmentedMap v B) ↔ Function.Injective B ∧ v ∉ B.range := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      have he : augmentedMap v B (WithLp.toLp 2 ((0:ℝ),x)) =
          augmentedMap v B (WithLp.toLp 2 ((0:ℝ),y)) := by simpa using hxy
      exact congrArg (fun z : WithLp 2 (ℝ × Space r) => z.ofLp.2) (h he)
    · rintro ⟨x, hx⟩
      have he : augmentedMap v B (WithLp.toLp 2 ((1:ℝ),(0:Space r))) =
          augmentedMap v B (WithLp.toLp 2 ((0:ℝ),x)) := by simpa using hx.symm
      have hz := congrArg (fun z : WithLp 2 (ℝ × Space r) => z.ofLp.1) (h he)
      norm_num at hz
  · rintro ⟨hB, hv⟩
    exact augmentedMap_injective v B hB hv

theorem continuous_augmentedMap {n r : ℕ} :
    Continuous (fun z : Space n × (Space r →L[ℝ] Space n) => augmentedMap z.1 z.2) := by
  have hs : Continuous (fun v : Space n => (ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (Space n) (ContinuousLinearMap.id ℝ ℝ)).continuous
  unfold augmentedMap
  exact (((hs.comp continuous_fst).clm_comp continuous_const).add
    (continuous_snd.clm_comp continuous_const)).clm_comp continuous_const

theorem isOpen_affine_full_rank {n r : ℕ} :
    IsOpen {z : Space n × (Space r →L[ℝ] Space n) |
      Function.Injective z.2 ∧ z.1 ∉ z.2.range} := by
  have he : {z : Space n × (Space r →L[ℝ] Space n) |
      Function.Injective z.2 ∧ z.1 ∉ z.2.range} =
      (fun z : Space n × (Space r →L[ℝ] Space n) => augmentedMap z.1 z.2) ⁻¹'
        {A | Function.Injective A} := by
    ext z
    exact (augmentedMap_injective_iff z.1 z.2).symm
  rw [he]
  exact ContinuousLinearMap.isOpen_injective.preimage continuous_augmentedMap

end MultilinearRotationalCurvature
