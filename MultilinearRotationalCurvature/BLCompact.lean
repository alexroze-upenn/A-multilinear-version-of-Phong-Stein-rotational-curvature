/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLGaps

/-! Compactness makes the normalized kernel bound uniform in all frames. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MultilinearRotationalCurvature

/-- A compact set turns uniform neighborhood bounds into one global bound.
No topology or finiteness is needed on the auxiliary index type. -/
theorem compact_uniform_bound {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (F : X → I → ℝ)
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ i, F y i ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ i, F x i ≤ C := by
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
  have hs : 0 ≤ ∑ j ∈ t, C j := Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨1+∑ j ∈ t, C j, by linarith, ?_⟩
  intro x hxK i
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hxK)
  obtain ⟨hjt, hxU⟩ := mem_iUnion.mp hj
  have hsum : C j ≤ ∑ j ∈ t, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) hjt
  exact (hU j hxU i).trans (by linarith)

/-- Orthogonal operators as a closed bounded subset of the operator space. -/
def orthogonalOperators (n : ℕ) : Set (Space n →L[ℝ] Space n) :=
  {A | ∀ x, ‖A x‖ = ‖x‖}

theorem isCompact_orthogonalOperators (n : ℕ) : IsCompact (orthogonalOperators n) := by
  have hc : IsClosed (orthogonalOperators n) := by
    have he : orthogonalOperators n = ⋂ x : Space n,
        {A : Space n →L[ℝ] Space n | ‖A x‖ = ‖x‖} := by ext A; simp [orthogonalOperators]
    rw [he]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have hsub : orthogonalOperators n ⊆ Metric.closedBall (0 : Space n →L[ℝ] Space n) 1 := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact A.opNorm_le_bound (by norm_num) (fun x => by rw [hA x]; simp)
  exact (isCompact_closedBall (0 : Space n →L[ℝ] Space n) 1).of_isClosed_subset hc hsub

/-- Every norm-preserving endomorphism in finite dimension is an orthogonal
equivalence, so this compact operator model loses no frames. -/
theorem orthogonalOperator_equiv {n : ℕ} (A : Space n →L[ℝ] Space n)
    (hA : A ∈ orthogonalOperators n) :
    ∃ U : Space n ≃ₗᵢ[ℝ] Space n, U.toContinuousLinearEquiv.toContinuousLinearMap = A := by
  let L : Space n →ₗᵢ[ℝ] Space n := { toLinearMap := A.toLinearMap, norm_map' := hA }
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L hs, ?_⟩
  ext x
  rfl

/-- Rotating data by a continuous linear operator; used on the compact
operator model of orthogonal frames. -/
def rotateOperator {n m : ℕ} (r : Fin m → ℕ)
    (D : BLParameters (n := n) r) (A : Space n →L[ℝ] Space n) : BLParameters (n := n) r :=
  (fun k => A (D.1 k), (fun k => A.comp (D.2.1 k)), D.2.2)

@[fun_prop] theorem continuous_rotateOperator {n m : ℕ} (r : Fin m → ℕ) :
    Continuous (fun z : BLParameters (n := n) r × (Space n →L[ℝ] Space n) =>
      rotateOperator r z.1 z.2) := by
  unfold rotateOperator
  fun_prop

theorem admissible_rotateOperator {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (A : Space n →L[ℝ] Space n) (hA : A ∈ orthogonalOperators n)
    (D : BLParameters (n := n) r) (hD : BLAdmissible r p D) :
    BLAdmissible r p (rotateOperator r D A) := by
  obtain ⟨U, hU⟩ := orthogonalOperator_equiv A hA
  have hh := admissible_rotate r p U D hD
  change BLAdmissible r p (rotateOperator r D U.toContinuousLinearEquiv.toContinuousLinearMap) at hh
  rw [hU] at hh
  exact hh

/-- The weighted product of normalized affine kernels. -/
def normalizedKernelProduct {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (D : BLParameters (n := n) r) (lam : Fin n → ℝ) : ℝ :=
  ∏ k, (∫ x in Metric.closedBall 0 D.2.2,
    (anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) ^ (-((r k : ℝ)+1))) ^ p k

/-- One normalized bound uniform on K, over every orthogonal frame, and over
all normalized singular values. -/
theorem compact_normalized_kernel_product {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k*((r k : ℝ)+1) = n)
    (K : Set (BLParameters (n := n) r)) (hK : IsCompact K)
    (hKad : K ⊆ {D | BLAdmissible r p D}) :
    ∃ C : ℝ, 0 < C ∧ ∀ D ∈ K, ∀ (U : Space n ≃ₗᵢ[ℝ] Space n)
      (lam : Fin n → ℝ), Antitone lam → (∑ i, lam i) = 0 →
        normalizedKernelProduct r p (rotateParameters r U D) lam ≤ C := by
  let L := (fun z : BLParameters (n := n) r × (Space n →L[ℝ] Space n) =>
    rotateOperator r z.1 z.2) '' (K ×ˢ orthogonalOperators n)
  have hL : IsCompact L := (hK.prod (isCompact_orthogonalOperators n)).image
    (continuous_rotateOperator r)
  have hLad : ∀ E ∈ L, BLAdmissible r p E := by
    rintro E ⟨⟨D, A⟩, ⟨hD, hA⟩, rfl⟩
    exact admissible_rotateOperator r p A hA D (hKad hD)
  let I := {lam : Fin n → ℝ // Antitone lam ∧ (∑ i, lam i) = 0}
  have hlocal (E : BLParameters (n := n) r) (hE : E ∈ L) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in 𝓝 E, ∀ lam : I,
        normalizedKernelProduct r p D lam.val ≤ C := by
    obtain ⟨C, hC, hbound⟩ := local_normalized_kernel_product hn r p hp hscale E (hLad E hE)
    refine ⟨C, hC, hbound.mono ?_⟩
    intro D hD lam
    exact hD lam.val lam.prop.1 lam.prop.2
  obtain ⟨C, hC, hbound⟩ := compact_uniform_bound L hL
    (fun D (lam : I) => normalizedKernelProduct r p D lam.val) hlocal
  refine ⟨C, hC, ?_⟩
  intro D hD U lam horder hsum
  have hmem : rotateParameters r U D ∈ L := by
    refine ⟨(D, U.toContinuousLinearEquiv.toContinuousLinearMap), ⟨hD, ?_⟩, rfl⟩
    intro x
    exact U.norm_map x
  exact hbound _ hmem ⟨lam, horder, hsum⟩

end MultilinearRotationalCurvature
