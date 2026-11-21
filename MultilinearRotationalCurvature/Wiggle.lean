/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Module
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace MultilinearRotationalCurvature

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Adding a normal outside S increases the intersection dimension by one
whenever the comparison subspace contains the normal. -/
theorem finrank_normal_sup_inf (S V : Submodule ℝ E) (v : E)
    (hv : v ∉ S) (hvV : v ∈ V) :
    finrank ℝ ↥((Submodule.span ℝ {v} ⊔ S) ⊓ V) =
      1 + finrank ℝ ↥(S ⊓ V) := by
  rw [sup_inf_assoc_of_le S (Submodule.span_le.mpr (by simpa)), sup_comm]
  rw [Submodule.finrank_sup_span_singleton (p := S ⊓ V) (fun h => hv h.1)]
  exact Nat.add_comm _ _

/-- Rank cannot drop under sufficiently small perturbations. -/
theorem eventually_finrank_range_le (A : E →L[ℝ] F) :
    ∀ᶠ B in 𝓝 A, finrank ℝ A.range ≤ finrank ℝ B.range := by
  have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
    (finrank ℝ A.range)
  have hmem : (A : E →L[ℝ] F) ∈
      {B : E →L[ℝ] F | (finrank ℝ A.range : Cardinal) ≤ B.toLinearMap.rank} := by
    change (finrank ℝ A.range : Cardinal) ≤ Module.rank ℝ A.range
    rw [← Module.finrank_eq_rank]
  have he := ho.mem_nhds hmem
  filter_upwards [he] with B hB
  change (finrank ℝ A.range : Cardinal) ≤ Module.rank ℝ B.range at hB
  rw [← Module.finrank_eq_rank] at hB
  exact_mod_cast hB

/-- Nullity cannot increase under sufficiently small perturbations. -/
theorem eventually_finrank_ker_le (A : E →L[ℝ] F) :
    ∀ᶠ B in 𝓝 A, finrank ℝ B.ker ≤ finrank ℝ A.ker := by
  filter_upwards [eventually_finrank_range_le A] with B hB
  have hA := A.toLinearMap.finrank_range_add_finrank_ker
  have hB' := B.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ E at hA
  change finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ E at hB'
  omega

/-- All orthogonal projections lie in this compact set. Idempotence and
contractivity suffice for the compactness argument. -/
def contractionProjections : Set (E →L[ℝ] E) :=
  {P | P * P = P ∧ ‖P‖ ≤ 1}

theorem isCompact_contractionProjections :
    IsCompact (contractionProjections (E := E)) := by
  have hc : IsClosed (contractionProjections (E := E)) :=
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset hc
    (fun P hP => by simpa only [Metric.mem_closedBall, dist_zero_right] using hP.2)

omit [FiniteDimensional ℝ E] in
/-- Kernel of a restricted map computes the corresponding intersection dimension. -/
theorem finrank_ker_restrict (A : E →L[ℝ] F) (S : Submodule ℝ E) :
    finrank ℝ (A.comp S.subtypeL).ker = finrank ℝ ↥(S ⊓ A.ker) := by
  have hmap : ((A.comp S.subtypeL).ker).map S.subtype = S ⊓ A.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxS, hxA⟩
      exact ⟨⟨x, hxS⟩, hxA, rfl⟩
  rw [← Submodule.finrank_map_subtype_eq S (A.comp S.subtypeL).ker, hmap]

omit [FiniteDimensional ℝ E] in
/-- For an idempotent, its image is the fixed-point space. -/
theorem range_eq_ker_residual (P : E →L[ℝ] E) (hP : P * P = P) :
    P.range = (ContinuousLinearMap.id ℝ E - P).ker := by
  ext x
  change (∃ y, P y = x) ↔ x - P x = 0
  constructor
  · rintro ⟨y, rfl⟩
    have h := congrArg (fun A : E →L[ℝ] E => A y) hP
    exact sub_eq_zero.mpr h.symm
  · intro h
    exact ⟨x, (sub_eq_zero.mp h).symm⟩

/-- The intersection dimension is upper semicontinuous along convergent projections. -/
theorem eventually_finrank_inf_range_le {P : E →L[ℝ] E}
    {Ps : ℕ → E →L[ℝ] E} (hPs : ∀ i, Ps i * Ps i = Ps i)
    (hP : P * P = P) (ht : Tendsto Ps atTop (𝓝 P)) (S : Submodule ℝ E) :
    ∀ᶠ i in atTop,
      finrank ℝ ↥(S ⊓ (Ps i).range) ≤ finrank ℝ ↥(S ⊓ P.range) := by
  have hc : Continuous (fun Q : E →L[ℝ] E =>
      (ContinuousLinearMap.id ℝ E - Q).comp S.subtypeL) :=
    (continuous_const.sub continuous_id).clm_comp continuous_const
  have he := (hc.tendsto P |>.comp ht).eventually
    (eventually_finrank_ker_le ((ContinuousLinearMap.id ℝ E - P).comp S.subtypeL))
  filter_upwards [he] with i hi
  change finrank ℝ ((ContinuousLinearMap.id ℝ E - Ps i).comp S.subtypeL).ker ≤
    finrank ℝ ((ContinuousLinearMap.id ℝ E - P).comp S.subtypeL).ker at hi
  rw [finrank_ker_restrict, finrank_ker_restrict,
    ← range_eq_ker_residual _ hP, ← range_eq_ker_residual _ (hPs i)] at hi
  exact hi

/-- Uniform stability of the dimension inequality, in projection coordinates.
This is the compactness step in WiggleRoomProposition. -/
theorem projection_wiggle {m : ℕ} (S : Fin m → Submodule ℝ E)
    (v : Fin m → E) (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hbase : ∀ V : Submodule ℝ E,
      (∑ k, if v k ∈ V then p k * (1 + (finrank ℝ ↥(S k ⊓ V) : ℝ)) else 0) ≤
        (finrank ℝ V : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ contractionProjections (E := E),
      (∑ k, if ‖v k - P (v k)‖ < δ then
        p k * (1 + (finrank ℝ ↥(S k ⊓ P.range) : ℝ)) else 0) ≤
          (finrank ℝ P.range : ℝ) := by
  classical
  by_contra! h
  have hepspos (i : ℕ) : 0 < 1 / ((i : ℝ) + 1) := by positivity
  choose Ps hPs hbad using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (hepspos i)
  obtain ⟨P, hP, φ, hφ, ht⟩ := isCompact_contractionProjections.tendsto_subseq hPs
  have hdim := ht.eventually (eventually_finrank_range_le P)
  have hinter (k : Fin m) := eventually_finrank_inf_range_le
    (fun i => (hPs (φ i)).1) hP.1 ht (S k)
  have heps : Tendsto (fun i => 1 / ((φ i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hterms (k : Fin m) : ∀ᶠ i in atTop,
      (if ‖v k - Ps (φ i) (v k)‖ < 1 / ((φ i : ℝ) + 1) then
        p k * (1 + (finrank ℝ ↥(S k ⊓ (Ps (φ i)).range) : ℝ)) else 0) ≤
      (if v k ∈ P.range then p k * (1 + (finrank ℝ ↥(S k ⊓ P.range) : ℝ)) else 0) := by
    by_cases hk : v k ∈ P.range
    · filter_upwards [hinter k] with i hi
      rw [ite_eq_left hk]
      split_ifs
      · exact mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1 : ℝ)) (Nat.cast_le.mpr hi)) (hp k)
      · exact mul_nonneg (hp k) (by positivity)
    · have hne : v k - P (v k) ≠ 0 := by
        intro hz
        apply hk
        rw [range_eq_ker_residual P hP.1]
        exact hz
      have hpos : 0 < ‖v k - P (v k)‖ := norm_pos_iff.mpr hne
      have hc : Continuous (fun Q : E →L[ℝ] E => ‖v k - Q (v k)‖) :=
        (continuous_const.sub ((ContinuousLinearMap.apply ℝ E (v k)).continuous)).norm
      have hnorm := (hc.tendsto P |>.comp ht).eventually
        (lt_mem_nhds (half_lt_self hpos))
      have hsmall := heps.eventually (gt_mem_nhds (half_pos hpos))
      filter_upwards [hnorm, hsmall] with i hi hi'
      change ‖v k - P (v k)‖ / 2 < ‖v k - Ps (φ i) (v k)‖ at hi
      have hnot : ¬ ‖v k - Ps (φ i) (v k)‖ < 1 / ((φ i : ℝ) + 1) :=
        not_lt_of_ge (le_of_lt (hi'.trans hi))
      rw [ite_eq_right hk, ite_eq_right hnot]
  obtain ⟨i, hi, hi'⟩ := (hdim.and (eventually_all.mpr hterms)).exists
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hi' k)
  have hle := hsum.trans ((hbase P.range).trans (Nat.cast_le.mpr hi))
  exact (not_le_of_gt (hbad (φ i))) hle

/-- Uniform WiggleRoom in terms of distance of the normals themselves. -/
theorem subspace_wiggle {m : ℕ} (S : Fin m → Submodule ℝ E)
    (v : Fin m → E) (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hv : ∀ k, v k ∉ S k)
    (hbase : ∀ V : Submodule ℝ E,
      (∑ k, if v k ∈ V then
        p k * (finrank ℝ ↥((Submodule.span ℝ {v k} ⊔ S k) ⊓ V) : ℝ) else 0) ≤
        (finrank ℝ V : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Submodule ℝ E,
      (∑ k, if Metric.infDist (v k) (V : Set E) < δ then
        p k * (1 + (finrank ℝ ↥(S k ⊓ V) : ℝ)) else 0) ≤ (finrank ℝ V : ℝ) := by
  classical
  have hbase' : ∀ V : Submodule ℝ E,
      (∑ k, if v k ∈ V then p k * (1 + (finrank ℝ ↥(S k ⊓ V) : ℝ)) else 0) ≤
        (finrank ℝ V : ℝ) := by
    intro V
    convert hbase V using 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rw [finrank_normal_sup_inf (S k) V (v k) (hv k) hk]
      simp
    · rfl
  obtain ⟨δ, hδ, hgood⟩ := projection_wiggle S v p hp hbase'
  refine ⟨δ, hδ, fun V => ?_⟩
  have h := hgood V.starProjection
    ⟨V.isIdempotentElem_starProjection, V.starProjection_norm_le⟩
  have hRange : (V.starProjection : E →ₗ[ℝ] E).range = V := V.range_starProjection
  rw [hRange] at h
  simpa only [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm] using h

/-- WiggleRoomProposition, with the paper's near-affine-plane index set.
For finite-dimensional domains the continuous linear maps here are precisely
ordinary linear maps; no injectivity is needed for this implication. -/
theorem wiggleRoomProposition {m : ℕ} {D : Fin m → Type*}
    [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
    (B : ∀ k, D k →L[ℝ] E) (v : Fin m → E) (p : Fin m → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hv : ∀ k, v k ∉ (B k).range)
    (hbase : ∀ V : Submodule ℝ E,
      (∑ k, if v k ∈ V then
        p k * (finrank ℝ ↥((Submodule.span ℝ {v k} ⊔ (B k).range) ⊓ V) : ℝ) else 0) ≤
        (finrank ℝ V : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ V : Submodule ℝ E,
      (∑ k, if ∃ x : D k, ‖x‖ < ε ∧
          Metric.infDist (v k + B k x) (V : Set E) < ε then
        p k * (1 + (finrank ℝ ↥((B k).range ⊓ V) : ℝ)) else 0) ≤
          (finrank ℝ V : ℝ) := by
  classical
  obtain ⟨δ, hδ, hgood⟩ := subspace_wiggle (fun k => (B k).range) v p hp hv hbase
  let C : ℝ := 1 + ∑ k, ‖B k‖
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => norm_nonneg (B k))
  let ε := δ / C
  have hε : 0 < ε := div_pos hδ hC
  refine ⟨ε, hε, fun V => ?_⟩
  have near_imp (k : Fin m) (hnear : ∃ x : D k, ‖x‖ < ε ∧
      Metric.infDist (v k + B k x) (V : Set E) < ε) :
      Metric.infDist (v k) (V : Set E) < δ := by
    obtain ⟨x, hx, hxV⟩ := hnear
    have hBk : 1 + ‖B k‖ ≤ C := add_le_add (le_refl 1)
      (Finset.single_le_sum (fun i _ => norm_nonneg (B i)) (Finset.mem_univ k))
    have hd : dist (v k) (v k + B k x) ≤ ‖B k‖ * ε := by
      simpa [dist_eq_norm] using
        (B k).le_opNorm x |>.trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
    calc
      _ ≤ Metric.infDist (v k + B k x) (V : Set E) + dist (v k) (v k + B k x) :=
        Metric.infDist_le_infDist_add_dist
      _ < ε + ‖B k‖ * ε := add_lt_add_of_lt_of_le hxV hd
      _ = (1 + ‖B k‖) * ε := by ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right hBk hε.le
      _ = δ := by dsimp [ε]; rw [mul_div_cancel₀ δ (ne_of_gt hC)]
  apply le_trans (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => ?_)) (hgood V)
  by_cases hn : ∃ x : D k, ‖x‖ < ε ∧ Metric.infDist (v k + B k x) (V : Set E) < ε
  · rw [ite_eq_left hn, ite_eq_left (near_imp k hn)]
  · rw [ite_eq_right hn]
    split_ifs
    · exact mul_nonneg (hp k) (by positivity)
    · exact le_rfl

/-- The paper's version with ordinary linear maps on Euclidean domains.
Continuity follows from finite dimensionality and is not an added hypothesis. -/
theorem wiggleRoomProposition_linear {m : ℕ} (r : Fin m → ℕ)
    (B : ∀ k, Space (r k) →ₗ[ℝ] E) (v : Fin m → E) (p : Fin m → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hv : ∀ k, v k ∉ (B k).range)
    (hbase : ∀ V : Submodule ℝ E,
      (∑ k, if v k ∈ V then
        p k * (finrank ℝ ↥((Submodule.span ℝ {v k} ⊔ (B k).range) ⊓ V) : ℝ) else 0) ≤
        (finrank ℝ V : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ V : Submodule ℝ E,
      (∑ k, if ∃ x : Space (r k), ‖x‖ < ε ∧
          Metric.infDist (v k + B k x) (V : Set E) < ε then
        p k * (1 + (finrank ℝ ↥((B k).range ⊓ V) : ℝ)) else 0) ≤
          (finrank ℝ V : ℝ) := by
  exact wiggleRoomProposition (fun k => (B k).toContinuousLinearMap) v p hp hv hbase

end MultilinearRotationalCurvature
