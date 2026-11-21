/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutLocal
import Mathlib.Topology.Separation.Hausdorff

/-! Analytic reduction of nonsingular root counting to bounds on a dense set
of right-hand sides. No algebraic degree estimate is assumed in the proved
base cases, and no external Bézout axiom is imported here. -/
noncomputable section
namespace MultilinearRotationalCurvature.Bezout

/-- Any finite family of distinct nonsingular zeros persists as a family of
distinct solutions for all sufficiently small right-hand sides. -/
theorem finite_roots_persist {N k : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (x : Fin k → Space N) (hinj : Function.Injective x)
    (hx : ∀ i, polynomialSystem P (x i) = 0)
    (hr : ∀ i, Function.Surjective (fderiv ℝ (polynomialSystem P) (x i))) :
    ∃ V : Set (EuclideanSpace ℝ ι), IsOpen V ∧ 0 ∈ V ∧
      ∀ y ∈ V, ∃ z : Fin k → Space N, Function.Injective z ∧
        ∀ i, polynomialSystem P (z i) = y := by
  classical
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range x).t2_separation
  have hnb (i : Fin k) := exists_target_neighborhood hι P (x i) (hr i)
    (U (x i)) (hU (x i)).2 (hU (x i)).1
  choose V hVo hVmem hVroot using hnb
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite hVo, ?_, ?_⟩
  · exact Set.mem_iInter.mpr (fun i => hx i ▸ hVmem i)
  · intro y hy
    choose z hzU hz using (fun i => hVroot i y (Set.mem_iInter.mp hy i))
    refine ⟨z, ?_, hz⟩
    intro i j heq
    by_contra hij
    have hne : x i ≠ x j := fun h => hij (hinj h)
    have hd := hdisj (Set.mem_range_self i) (Set.mem_range_self j) hne
    apply Set.disjoint_left.mp hd (hzU i)
    rw [heq]
    exact hzU j

/-- A bound on the *whole* fibers on any dense set of right-hand sides bounds
the nonsingular zero fiber, even when that zero fiber has additional
positive-dimensional components. This theorem is a reduction: it does not
supply the dense fiber bound itself. -/
theorem nonsingular_bound_of_dense_fiber_bound {N : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (P : ι → MvPolynomial (Fin N) ℝ)
    (D : ℕ) (S : Set (EuclideanSpace ℝ ι)) (hS : Dense S)
    (hbound : ∀ y ∈ S, ({x : Space N | polynomialSystem P x = y}).encard ≤ (D : ℕ∞)) :
    ({x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤ (D : ℕ∞) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  obtain ⟨x, hx, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ k).mp hk
  obtain ⟨V, hVo, hV0, hV⟩ := finite_roots_persist hι P x hinj
    (fun i => (hx i).1) (fun i => (hx i).2)
  obtain ⟨y, hyS, hyV⟩ := hS.exists_mem_open hVo ⟨0, hV0⟩
  obtain ⟨z, hz, hzy⟩ := hV y hyV
  have hl : (k : ℕ∞) ≤ ({x : Space N | polynomialSystem P x = y}).encard :=
    (Set.le_encard_iff_exists_fin_injective _ k).mpr ⟨z, hzy, hz⟩
  exact hl.trans (hbound y hyS)

end MultilinearRotationalCurvature.Bezout
