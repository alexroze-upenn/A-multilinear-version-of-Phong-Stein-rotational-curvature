/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLSublevel
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Set Submodule Module
namespace MultilinearRotationalCurvature

/-- The first `q` rows (indices start at zero). -/
def rowPrefix (n q : ℕ) : Set (Fin n) := {i | i.val < q}

/-- Greedy elimination preserves the span of every initial segment. -/
theorem exists_prefix_basis {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (v : Fin n → V) :
    ∃ s : Set (Fin n), LinearIndepOn ℝ v s ∧
      ∀ q ≤ n, span ℝ (v '' (s ∩ rowPrefix n q)) = span ℝ (v '' rowPrefix n q) := by
  classical
  have aux : ∀ m ≤ n, ∃ s : Set (Fin n), s ⊆ rowPrefix n m ∧
      LinearIndepOn ℝ v s ∧ ∀ q ≤ m,
        span ℝ (v '' (s ∩ rowPrefix n q)) = span ℝ (v '' rowPrefix n q) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, empty_subset _, linearIndepOn_empty _ _, ?_⟩
      intro q hq
      have : q = 0 := by omega
      subst q
      simp [rowPrefix]
    | succ m ih =>
      intro hm
      obtain ⟨s, hs, hi, hp⟩ := ih (by omega)
      let j : Fin n := ⟨m, by omega⟩
      have hj : j ∉ s := by
        intro h
        have := hs h
        change m < m at this
        omega
      have hpre : rowPrefix n (m+1) = insert j (rowPrefix n m) := by
        ext i
        simp only [rowPrefix, mem_ofPred_eq, mem_insert_iff]
        constructor
        · intro h
          by_cases he : i.val = m
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (by omega)
        · rintro (rfl | h) <;> dsimp [j] at * <;> omega
      have hfull : span ℝ (v '' s) = span ℝ (v '' rowPrefix n m) := by
        simpa only [inter_eq_left.mpr hs] using hp m le_rfl
      have hchoose : ∃ t : Set (Fin n), s ⊆ t ∧ t ⊆ insert j s ∧
          LinearIndepOn ℝ v t ∧
          span ℝ (v '' t) = span ℝ (v '' insert j s) := by
        by_cases h : v j ∈ span ℝ (v '' s)
        · refine ⟨s, Subset.rfl, subset_insert _ _, hi, ?_⟩
          rw [image_insert_eq, span_insert_eq_span h]
        · exact ⟨insert j s, subset_insert _ _, Subset.rfl,
            (linearIndepOn_insert hj).mpr ⟨hi, h⟩, rfl⟩
      obtain ⟨t, hst, hts, hit, hspan⟩ := hchoose
      have ht : t ⊆ rowPrefix n (m+1) := by
        rw [hpre]
        exact fun i hi => insert_subset_insert hs (hts hi)
      refine ⟨t, ht, hit, ?_⟩
      intro q hq
      by_cases hqm : q ≤ m
      · have he : t ∩ rowPrefix n q = s ∩ rowPrefix n q := by
          ext i
          constructor
          · rintro ⟨h, hq'⟩
            rcases hts h with hji | hsi
            · subst i
              change m < q at hq'
              omega
            · exact ⟨hsi, hq'⟩
          · exact fun ⟨h, hq'⟩ => ⟨hst h, hq'⟩
        rw [he]
        exact hp q hqm
      · have : q = m+1 := by omega
        subst q
        rw [inter_eq_left.mpr ht, hspan, image_insert_eq, span_insert, hfull,
          ← span_insert, ← image_insert_eq, ← hpre]
  obtain ⟨s, _, hi, hp⟩ := aux n le_rfl
  exact ⟨s, hi, hp⟩

/-- A coordinate row of a linear map, viewed as a linear form. -/
def coordinateRow {r n : ℕ} (B : Space r →L[ℝ] Space n) (i : Fin n) :
    Module.Dual ℝ (Space r) :=
  (EuclideanSpace.proj i).toLinearMap.comp B.toLinearMap

@[simp] theorem coordinateRow_apply {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (i : Fin n) (x : Space r) :
    coordinateRow B i x = B x i := rfl

/-- Injectivity is exactly what ensures the rows span the whole dual. -/
theorem coordinateRows_span_top {r n : ℕ} (B : Space r →L[ℝ] Space n)
    (hB : Function.Injective B) : span ℝ (range (coordinateRow B)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  have hBx : B x ≠ 0 := by
    intro h
    exact hx (hB (by simpa using h))
  obtain ⟨i, hi⟩ : ∃ i, B x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hBx (by ext i; exact h i)
  exact ⟨coordinateRow B i, ⟨i, rfl⟩, hi⟩

/-- Independent rows can be chosen so that every prefix contains exactly
as many selected rows as its rank. The coordinate map is constructed here,
rather than requested as an additional hypothesis. -/
theorem exists_flag_row_coordinates {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (hB : Function.Injective B) :
    ∃ (A : Space r ≃L[ℝ] Space r) (pivot : Fin r → Fin n),
      Function.Injective pivot ∧ (∀ x j, A x j = B x (pivot j)) ∧
      ∀ q ≤ n, finrank ℝ (span ℝ (coordinateRow B '' rowPrefix n q)) =
        Fintype.card {j : Fin r // (pivot j).val < q} := by
  classical
  obtain ⟨s, hi, hp⟩ := exists_prefix_basis (coordinateRow B)
  have hPn : rowPrefix n n = univ := by ext i; simp [rowPrefix]
  have hspan : span ℝ (range (fun i : s => coordinateRow B i)) = ⊤ := by
    have he : range (fun i : s => coordinateRow B i) = coordinateRow B '' s := by
      ext f
      simp only [mem_range, mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, i.prop, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, h⟩, rfl⟩
    rw [he]
    have hh := hp n le_rfl
    simpa only [hPn, inter_univ, image_univ, coordinateRows_span_top B hB] using hh
  have hli : LinearIndependent ℝ (fun i : s => coordinateRow B i) := hi
  let b₀ : Basis s ℝ (Module.Dual ℝ (Space r)) := Basis.mk hli hspan.ge
  have hc : Fintype.card s = r := by
    simpa [Space, Subspace.dual_finrank_eq] using (Module.finrank_eq_card_basis b₀).symm
  let e : s ≃ Fin r := Fintype.equivFinOfCardEq hc
  let pivot : Fin r → Fin n := fun j => (e.symm j).val
  let b : Basis (Fin r) ℝ (Module.Dual ℝ (Space r)) := b₀.reindex e
  let L : Space r ≃ₗ[ℝ] Space r :=
    ((Module.evalEquiv ℝ (Space r)).trans b.dualBasis.equivFun).trans
      (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let A : Space r ≃L[ℝ] Space r := L.toContinuousLinearEquiv
  refine ⟨A, pivot, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · intro x j
    change b.dualBasis.equivFun ((Module.evalEquiv ℝ (Space r)) x) j = _
    rw [Basis.dualBasis_equivFun]
    change b j x = _
    change ((b₀.reindex e) j) x = _
    rw [Basis.reindex_apply]
    change ((Basis.mk (v := fun i : s => coordinateRow B i) hli hspan.ge) (e.symm j)) x = _
    rw [Basis.mk_apply]
    rfl
  · intro q hq
    let T : Set (Fin n) := s ∩ rowPrefix n q
    have he : range (fun i : T => coordinateRow B i) = coordinateRow B '' T := by
      ext f
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, i.prop, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, h⟩, rfl⟩
    have hdim := finrank_span_eq_card (hi.mono (inter_subset_left : T ⊆ s))
    change finrank ℝ (span ℝ (range (fun i : T => coordinateRow B i))) = _ at hdim
    rw [he, hp q hq] at hdim
    have hcard : Fintype.card {j : Fin r // (pivot j).val < q} = Fintype.card T := by
      apply Fintype.card_congr
      exact {
        toFun := fun j => ⟨pivot j, (e.symm j.val).prop, j.prop⟩
        invFun := fun i => ⟨e ⟨i.val, i.prop.1⟩, by simpa [pivot, rowPrefix] using i.prop.2⟩
        left_inv := by intro j; apply Subtype.ext; simp [pivot]
        right_inv := by intro i; apply Subtype.ext; simp [pivot] }
    exact hdim.trans hcard.symm

/-- The anisotropic sublevel estimate with the flag-adapted rows supplied
by the theorem itself. No coordinate selection is assumed. -/
theorem anisotropic_affine_sublevel_of_injective {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (hB : Function.Injective B) (ε : ℝ) :
    ∃ (pivot : Fin r → Fin n) (C : ℝ), Function.Injective pivot ∧ 0 < C ∧
      (∀ q ≤ n, finrank ℝ (span ℝ (coordinateRow B '' rowPrefix n q)) =
        Fintype.card {j : Fin r // (pivot j).val < q}) ∧
      ∀ (v : Space n) (t : ℝ) (lam : Fin n → ℝ),
        MeasureTheory.volume {x : Space r | ‖x‖ ≤ ε ∧
          ‖WithLp.toLp 2 (fun i => Real.exp (lam i) * (v i + B x i))‖ ≤ Real.exp t} ≤
          ENNReal.ofReal C *
            ∏ j, ENNReal.ofReal (min 1 (Real.exp (t - lam (pivot j)))) := by
  obtain ⟨A, pivot, hp, hrow, hrank⟩ := exists_flag_row_coordinates B hB
  obtain ⟨C, hC, hbound⟩ := anisotropic_affine_sublevel_exists_constant B A pivot hrow ε
  exact ⟨pivot, C, hp, hC, hrank, hbound⟩

end MultilinearRotationalCurvature
