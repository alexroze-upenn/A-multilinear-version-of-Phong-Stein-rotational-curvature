/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalDerivatives
import MultilinearRotationalCurvature.AugmentedStability
import MultilinearRotationalCurvature.BLLocal

/-! Persistence and the uniform BL testing inequality near the base tuple. -/
noncomputable section
open Module Filter
open scoped Topology BigOperators InnerProductSpace
namespace MultilinearRotationalCurvature

theorem IsPolynomial.eventually_yDifferential_ne_zero {n : ℕ}
    {π : Space n × Space n → ℝ} (hπ : IsPolynomial π) (z₀ : Space n × Space n)
    (ha : yDifferential π z₀.1 z₀.2 ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, yDifferential π z.1 z.2 ≠ 0 := by
  have hb : fderiv ℝ (fun y => π (z₀.1,y)) z₀.2 ≠ 0 := by
    intro hz
    apply ha
    exact congrArg ContinuousLinearMap.toLinearMap hz
  have he := hπ.continuous_y_fderiv.continuousAt.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds hb)
  filter_upwards [he] with z hz
  intro hzero
  apply hz
  apply ContinuousLinearMap.ext
  intro v
  change yDifferential π z.1 z.2 v = 0
  rw [hzero]
  rfl

theorem unitYNormal_add_self_ne_zero {n : ℕ} (π : Space n × Space n → ℝ)
    (z₀ : Space n × Space n) (ha : yDifferential π z₀.1 z₀.2 ≠ 0) :
    unitYNormal π z₀ + unitYNormal π z₀ ≠ 0 := by
  have hn : unitYNormal π z₀ ≠ 0 := by
    intro hz
    have hnorm := unitYNormal_norm π z₀ ha
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  rw [← two_smul ℝ (unitYNormal π z₀)]
  exact smul_ne_zero (by norm_num) hn

theorem continuousAt_localFrameMixedMap {n r : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (z₀ : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (ha : yDifferential π z₀.1 z₀.2 ≠ 0) :
    ContinuousAt (fun z : Space n × Space n =>
      frameMixedMap π z.1 z.2 (localTangentFrame π z₀ z U)) z₀ :=
  hπ.continuous_mixed_fderiv.continuousAt.clm_comp
    (hπ.continuousAt_localTangentFrame z₀ U ha)

theorem eventually_localFrame_good {n r : ℕ} {π : Space n × Space n → ℝ}
    (hπ : IsPolynomial π) (z₀ : Space n × Space n) (U : Space r →ₗᵢ[ℝ] Space n)
    (ha : yDifferential π z₀.1 z₀.2 ≠ 0)
    (hU : ∀ v, U v ∈ (yDifferential π z₀.1 z₀.2).ker)
    (hB : Function.Injective (frameMixedMap π z₀.1 z₀.2 U))
    (hv : xNormal π z₀.1 z₀.2 ∉ (frameMixedMap π z₀.1 z₀.2 U).range) :
    ∀ᶠ z in 𝓝 z₀,
      (∀ v, localTangentFrame π z₀ z U v ∈ (yDifferential π z.1 z.2).ker) ∧
      Function.Injective (frameMixedMap π z.1 z.2 (localTangentFrame π z₀ z U)) ∧
      xNormal π z.1 z.2 ∉ (frameMixedMap π z.1 z.2 (localTangentFrame π z₀ z U)).range := by
  have hc : ContinuousAt (fun z : Space n × Space n =>
      (xNormal π z.1 z.2, frameMixedMap π z.1 z.2 (localTangentFrame π z₀ z U))) z₀ :=
    hπ.joint_xNormal_contDiff.continuous.continuousAt.prodMk
      (continuousAt_localFrameMixedMap hπ z₀ U ha)
  have he := hc.eventually (isOpen_affine_full_rank.mem_nhds (by
    change Function.Injective (frameMixedMap π z₀.1 z₀.2 (localTangentFrame π z₀ z₀ U)) ∧
      xNormal π z₀.1 z₀.2 ∉ (frameMixedMap π z₀.1 z₀.2 (localTangentFrame π z₀ z₀ U)).range
    rw [localTangentFrame_self π z₀ U hU]
    exact ⟨hB, hv⟩))
  have hs : ∀ᶠ z in 𝓝 z₀, unitYNormal π z₀ + unitYNormal π z ≠ 0 :=
    (continuousAt_const.add (hπ.continuousAt_unitYNormal z₀ ha)).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (unitYNormal_add_self_ne_zero π z₀ ha))
  filter_upwards [he, hs, hπ.eventually_yDifferential_ne_zero z₀ ha] with z hz hsz haz
  exact ⟨localTangentFrame_tangent π z₀ z U ha haz hU hsz, hz⟩

def localBLParameters {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (z : Fin m → Space n × Space n) : BLParameters (n := n) D.r :=
  ((fun k => xNormal (π k) (z k).1 (z k).2),
    (fun k => frameMixedMap (π k) (z k).1 (z k).2
      (localTangentFrame (π k) (x,y k) (z k) (D.frame k))), D.ε)

theorem localBLParameters_at_base {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ} (D : LocalBaseData π x y q) :
    localBLParameters D (fun k => (x,y k)) =
      ((fun k => xNormal (π k) x (y k)),
        (fun k => frameMixedMap (π k) x (y k) (D.frame k)), D.ε) := by
  unfold localBLParameters
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext k
  change frameMixedMap (π k) x (y k)
    (localTangentFrame (π k) (x,y k) (x,y k) (D.frame k)) =
      frameMixedMap (π k) x (y k) (D.frame k)
  rw [localTangentFrame_self (π k) (x,y k) (D.frame k) (D.tangent k)]

theorem continuousAt_localBLParameters {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (hpoly : ∀ k, IsPolynomial (π k))
    (h : LocalHypotheses π x y q) :
    ContinuousAt (localBLParameters D) (fun k => (x,y k)) := by
  have hn : ContinuousAt (fun z : Fin m → Space n × Space n =>
      fun k => xNormal (π k) (z k).1 (z k).2) (fun k => (x,y k)) :=
    continuousAt_pi.mpr (fun k =>
      (hpoly k).joint_xNormal_contDiff.continuous.continuousAt.comp (continuous_apply k).continuousAt)
  have hB : ContinuousAt (fun z : Fin m → Space n × Space n =>
      fun k => frameMixedMap (π k) (z k).1 (z k).2
        (localTangentFrame (π k) (x,y k) (z k) (D.frame k))) (fun k => (x,y k)) :=
    continuousAt_pi.mpr (fun k =>
      (continuousAt_localFrameMixedMap (hpoly k) (x,y k) (D.frame k) (h.1 k).2.1).comp
        (x := fun k => (x,y k))
        (f := fun z : Fin m → Space n × Space n => z k)
        (continuous_apply k).continuousAt)
  exact hn.prodMk (hB.prodMk continuousAt_const)


def LocalTupleGood {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (C : ℝ) (z : Fin m → Space n × Space n) : Prop :=
  (∀ k v, localTangentFrame (π k) (x,y k) (z k) (D.frame k) v ∈
    (yDifferential (π k) (z k).1 (z k).2).ker) ∧
  ∀ W : Space n ≃L[ℝ] Space n,
    |W.toLinearEquiv.toLinearMap.det| ≤ C * ∏ k,
      (blQ W.toContinuousLinearMap ((localBLParameters D z).1 k) ((localBLParameters D z).2.1 k) /
        (blOmega W.toContinuousLinearMap ((localBLParameters D z).1 k)
          ((localBLParameters D z).2.1 k) D.ε).toReal) ^ localBLExponent π x y q k

theorem LocalBaseData.eventually_testing {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (hn : 0 < n) (hpoly : ∀ k, IsPolynomial (π k))
    (h : LocalHypotheses π x y q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (fun k => (x,y k)), LocalTupleGood D C z := by
  have had : BLAdmissible D.r (localBLExponent π x y q)
      (localBLParameters D (fun k => (x,y k))) := by
    rw [localBLParameters_at_base]
    exact D.admissible
  obtain ⟨C, hC, he⟩ := local_blInequalityLemma hn D.r (localBLExponent π x y q)
    (localBLExponent_pos π x y q h.2.1) (D.scaling h) _ had
  have hBLe := (continuousAt_localBLParameters D hpoly h).eventually he
  have hg (k : Fin m) : ∀ᶠ z : Fin m → Space n × Space n in 𝓝 (fun k => (x,y k)),
      (∀ v, localTangentFrame (π k) (x,y k) (z k) (D.frame k) v ∈
        (yDifferential (π k) (z k).1 (z k).2).ker) ∧
      Function.Injective (frameMixedMap (π k) (z k).1 (z k).2
        (localTangentFrame (π k) (x,y k) (z k) (D.frame k))) ∧
      xNormal (π k) (z k).1 (z k).2 ∉
        (frameMixedMap (π k) (z k).1 (z k).2
          (localTangentFrame (π k) (x,y k) (z k) (D.frame k))).range := by
    have ht : Tendsto (fun z : Fin m → Space n × Space n => z k)
        (𝓝 (fun k => (x,y k))) (𝓝 (x,y k)) := (continuous_apply k).tendsto _
    exact ht.eventually (eventually_localFrame_good (hpoly k) (x,y k) (D.frame k)
      (h.1 k).2.1 (D.tangent k) (D.admissible.2.1 k) (D.admissible.2.2.1 k))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBLe, eventually_all.mpr hg] with z hBL hgood
  refine ⟨fun k => (hgood k).1, ?_⟩
  intro W
  exact hBL W (fun k => (hgood k).2.1) (fun k => (hgood k).2.2)

theorem LocalBaseData.testing_radius {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (hn : 0 < n) (hpoly : ∀ k, IsPolynomial (π k))
    (h : LocalHypotheses π x y q) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : Fin m → Space n × Space n,
      (∀ k, dist (z k) (x,y k) < δ) → LocalTupleGood D C z := by
  obtain ⟨C, hC, he⟩ := D.eventually_testing hn hpoly h
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro z hz
  exact hb ((dist_pi_lt_iff hδ).mpr hz)

end MultilinearRotationalCurvature
