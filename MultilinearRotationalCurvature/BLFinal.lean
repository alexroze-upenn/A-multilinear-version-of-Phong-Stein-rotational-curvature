/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLCompact
import MultilinearRotationalCurvature.SurfaceArea

/-! Final assembly of the Brascamp--Lieb inequality. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MultilinearRotationalCurvature

/-- The inverse-power integral in the closed-ball surface identity. -/
def blKernelIntegral {r n : ℕ} (W : Space n →L[ℝ] Space n)
    (v : Space n) (B : Space r →L[ℝ] Space n) (ε : ℝ) : ℝ :=
  ∫ x in Metric.closedBall 0 ε, ‖W (v+B x)‖ ^ (-((r : ℝ)+1))

/-- Restore the general determinant scale in the compact kernel bound.
This theorem is independent of the area formula. -/
theorem compact_weighted_kernel_bound {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k*((r k : ℝ)+1) = n)
    (K : Set (BLParameters (n := n) r)) (hK : IsCompact K)
    (hKad : K ⊆ {D | BLAdmissible r p D}) :
    ∃ C : ℝ, 0 < C ∧ ∀ D ∈ K, ∀ W : Space n ≃L[ℝ] Space n,
      |W.toLinearEquiv.toLinearMap.det| *
        (∏ k, (blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2) ^ p k) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := compact_normalized_kernel_product hn r p hp hscale K hK hKad
  refine ⟨C, hC, ?_⟩
  intro D hD W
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
  exact hbound D hD U lam horder hsum

/-- The BLInequalityLemma, using the proved surface-area identity.
Its axiom dependencies are only Lean's standard logical axioms. -/
theorem blInequalityLemma {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ) :
    BLInequalityClaim (n := n) r p := by
  intro hp hscale K hK hKad
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, ?_⟩
    intro D hD W
    have hEmpty : IsEmpty (Fin m) := ⟨fun k => by
      apply (hKad hD).2.2.1 k
      exact ⟨0, Subsingleton.elim _ _⟩⟩
    have := hEmpty
    have hdet : W.toLinearEquiv.toLinearMap.det = 1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (by simp [Space]) _
    simp [hdet]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨C, hC, hbound⟩ := compact_weighted_kernel_bound hnpos r p hp hscale K hK hKad
    refine ⟨C, hC, ?_⟩
    intro D hD W
    have hDad := hKad hD
    have hQ (k : Fin m) : 0 < blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) :=
      blQ_pos _ _ _ W.injective (hDad.2.1 k) (hDad.2.2.1 k)
    have hΩ (k : Fin m) : 0 < (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal :=
      blOmega_toReal_pos _ _ _ W.injective (hDad.2.1 k) (hDad.2.2.1 k) hDad.1
    let I : Fin m → ℝ := fun k => blKernelIntegral W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2
    have hratio (k : Fin m) : I k =
        (blOmega W.toContinuousLinearMap (D.1 k) (D.2.1 k) D.2.2).toReal /
          blQ W.toContinuousLinearMap (D.1 k) (D.2.1 k) := by
      rw [surface_area_identity_closedBall _ _ _ W.injective (hDad.2.1 k) (hDad.2.2.1 k) hDad.1]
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
    exact (le_div_iff₀ hP).mpr (hbound D hD W)

end MultilinearRotationalCurvature
