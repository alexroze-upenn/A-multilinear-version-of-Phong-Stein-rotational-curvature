/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLFinal

/-! Neighborhood-uniform form of the proved BL inequality. This makes
explicit the neighborhood step in the final paragraph of the manuscript. -/
noncomputable section
set_option maxHeartbeats 2000000
open Module MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MultilinearRotationalCurvature

theorem compact_uniform_bound_near {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (F : X → I → ℝ)
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ i, F y i ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ i, F x i ≤ C := by
  classical
  have hloc (x : K) : ∃ C : ℝ, 0 < C ∧ ∃ U : Set X,
      U ⊆ {y | ∀ i, F y i ≤ C} ∧ IsOpen U ∧ x.val ∈ U := by
    obtain ⟨C, hC, he⟩ := hlocal x x.prop
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
    exact ⟨C, hC, U, hU, ho, hx⟩
  choose C hC U hU ho hx using hloc
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hxK
    exact mem_iUnion.mpr ⟨⟨x, hxK⟩, hx ⟨x, hxK⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U ho hcover
  have hs : 0 ≤ ∑ j ∈ t, C j := Finset.sum_nonneg (fun j _ => (hC j).le)
  refine ⟨1 + ∑ j ∈ t, C j, by linarith, ⋃ j ∈ t, U j,
    isOpen_biUnion (fun j _ => ho j), ht, ?_⟩
  intro x hxU i
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
  obtain ⟨hjt, hxj⟩ := mem_iUnion.mp hj
  have hsum : C j ≤ ∑ j ∈ t, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) hjt
  exact (hU j hxj i).trans (by linarith)

/-- The singular-kernel estimate persists uniformly in all orthogonal frames
on a neighborhood of one admissible center. Nearby data are not assumed
admissible: the previously proved local estimates already freeze the needed
ranks and cutoffs at the center. -/
theorem local_rotated_normalized_kernel_product {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k * ((r k : ℝ) + 1) = n)
    (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
      ∀ (U : Space n ≃ₗᵢ[ℝ] Space n) (lam : Fin n → ℝ),
        Antitone lam → (∑ i, lam i) = 0 →
          normalizedKernelProduct r p (rotateParameters r U D) lam ≤ C := by
  let K := ({D₀} : Set (BLParameters (n := n) r)) ×ˢ orthogonalOperators n
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_orthogonalOperators n)
  let I := {lam : Fin n → ℝ // Antitone lam ∧ (∑ i, lam i) = 0}
  let F := fun (z : BLParameters (n := n) r × (Space n →L[ℝ] Space n)) (lam : I) =>
    normalizedKernelProduct r p (rotateOperator r z.1 z.2) lam.val
  have hlocal (z : BLParameters (n := n) r × (Space n →L[ℝ] Space n)) (hz : z ∈ K) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ lam : I, F w lam ≤ C := by
    have had : BLAdmissible r p (rotateOperator r z.1 z.2) := by
      apply admissible_rotateOperator r p z.2 hz.2 z.1
      simpa only [mem_singleton_iff.mp hz.1] using hD
    obtain ⟨C, hC, he⟩ := local_normalized_kernel_product hn r p hp hscale _ had
    refine ⟨C, hC, ((continuous_rotateOperator r).continuousAt.eventually he).mono ?_⟩
    intro w hw lam
    exact hw lam.val lam.prop.1 lam.prop.2
  obtain ⟨C, hC, O, hO, hKO, hbound⟩ := compact_uniform_bound_near K hK F hlocal
  have he : ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
      ∀ A ∈ orthogonalOperators n, (D,A) ∈ O := by
    apply (isCompact_orthogonalOperators n).eventually_forall_of_forall_eventually
    intro A hA
    exact hO.mem_nhds (hKO ⟨Set.mem_singleton D₀, hA⟩)
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with D hDO
  intro R lam horder hsum
  have hA : R.toContinuousLinearEquiv.toContinuousLinearMap ∈ orthogonalOperators n :=
    fun x => R.norm_map x
  exact hbound (D, R.toContinuousLinearEquiv.toContinuousLinearMap)
    (hDO _ hA) ⟨lam, horder, hsum⟩

theorem local_weighted_kernel_bound {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k*((r k : ℝ)+1) = n)
    (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
      ∀ W : Space n ≃L[ℝ] Space n,
      |W.toLinearEquiv.toLinearMap.det| *
        (∏ k, (blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2) ^ p k) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := local_rotated_normalized_kernel_product hn r p hp hscale D₀ hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with D hDbound
  intro W
  obtain ⟨U, lam, s, hs, horder, hsum, hdet, hkernel⟩ := normalized_affine_kernel W
  let I : Fin m → ℝ := fun k => ∫ x in Metric.closedBall 0 D.2.2,
    (anisotropicAffineNorm ((rotateParameters r U D).2.1 k)
      ((rotateParameters r U D).1 k) lam x) ^ (-((r k : ℝ)+1))
  have hI (k : Fin m) : 0 ≤ I k := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hIk (k : Fin m) : blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2 =
      s ^ (-((r k : ℝ)+1)) * I k := by
    unfold blKernelIntegral
    have hpoint (x : Space (r k)) :
        ‖W.toContinuousLinearMap (D.1 k+D.2.1 k x)‖ ^ (-((r k : ℝ)+1)) =
          s ^ (-((r k : ℝ)+1)) *
            (anisotropicAffineNorm ((rotateParameters r U D).2.1 k)
              ((rotateParameters r U D).1 k) lam x) ^ (-((r k : ℝ)+1)) :=
      hkernel (r k) (D.1 k) (D.2.1 k) ((r k : ℝ)+1) x
    calc
      _ = ∫ x in Metric.closedBall 0 D.2.2,
          s ^ (-((r k : ℝ)+1)) *
            (anisotropicAffineNorm ((rotateParameters r U D).2.1 k)
              ((rotateParameters r U D).1 k) lam x) ^ (-((r k : ℝ)+1)) :=
        integral_congr_ae (ae_of_all _ hpoint)
      _ = _ := integral_const_mul _ _
  have hexp : (∑ k, (-((r k : ℝ)+1))*p k) = -(n : ℝ) := by
    rw [← hscale, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hprod : (∏ k, (blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2) ^ p k) =
      s ^ (-(n : ℝ)) * normalizedKernelProduct r p (rotateParameters r U D) lam := by
    simp_rw [hIk, Real.mul_rpow (Real.rpow_nonneg hs.le _) (hI _), ← Real.rpow_mul hs.le]
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hs, hexp]
    rfl
  have hfactor : s^n * s ^ (-(n : ℝ)) = 1 := by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]
  rw [hprod, hdet, ← mul_assoc, hfactor, one_mul]
  exact hDbound U lam horder hsum



/-- Neighborhood-uniform form of BLInequalityLemma. Full affine rank is
explicit for the varying datum; local frame stability supplies it later. -/
theorem local_blInequalityLemma {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k * ((r k : ℝ) + 1) = n)
    (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
      ∀ W : Space n ≃L[ℝ] Space n,
      (∀ k, Function.Injective (D.2.1 k)) →
      (∀ k, D.1 k ∉ (D.2.1 k).range) →
      |W.toLinearEquiv.toLinearMap.det| ≤ C *
        ∏ k, (blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) /
          (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal) ^ p k := by
  obtain ⟨C, hC, hbound⟩ := local_weighted_kernel_bound hn r p hp hscale D₀ hD
  have hε : ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀, 0 < D.2.2 :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds hD.1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hε] with D hDlocal heps
  intro W hB hv
  have hQ (k : Fin m) : 0 < blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) :=
    blQ_pos _ _ _ W.injective (hB k) (hv k)
  have hΩ (k : Fin m) : 0 < (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal :=
    blOmega_toReal_pos _ _ _ W.injective (hB k) (hv k) heps
  let I : Fin m → ℝ := fun k => blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2
  have hratio (k : Fin m) : I k =
      (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal /
        blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) := by
    rw [surface_area_identity_closedBall _ _ _ W.injective (hB k) (hv k) heps]
    unfold I blKernelIntegral
    apply integral_congr_ae
    filter_upwards [] with x
    have he : ((r k : ℝ)+1) = ((r k+1 : ℕ) : ℝ) := by push_cast; rfl
    rw [he, Real.rpow_neg (norm_nonneg _) _, Real.rpow_natCast]
  have hI (k : Fin m) : 0 < I k := by rw [hratio]; exact div_pos (hΩ k) (hQ k)
  have hP : 0 < ∏ k, (I k)^p k := Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hI k) _
  have hrecip (k : Fin m) :
      (blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) /
        (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal)^p k =
          ((I k)^p k)⁻¹ := by
    rw [← Real.inv_rpow (hI k).le, hratio, inv_div]
  simp_rw [hrecip]
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  exact (le_div_iff₀ hP).mpr (hDlocal W)
end MultilinearRotationalCurvature
