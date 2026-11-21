/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open scoped BigOperators
namespace MultilinearRotationalCurvature.Bezout

/-- Exponent vectors in a weighted degree simplex. -/
def WeightedExponents (ι : Type*) [Fintype ι] (d : ι → ℕ) (t : ℕ) :=
  {a : ι → ℕ // ∑ i, d i * a i ≤ t}

theorem weightedExponents_finite {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) : Finite (WeightedExponents ι d t) := by
  have hs : Set.Finite {a : ι → ℕ | ∀ i, a i ≤ t} :=
    Set.Finite.pi' (fun _ => Set.finite_le_nat t)
  refine @Set.Finite.to_subtype (ι → ℕ) {a | ∑ i, d i * a i ≤ t} (hs.subset ?_)
  intro a ha i
  have hi : d i * a i ≤ t := (Finset.single_le_sum (fun j _ => Nat.zero_le (d j * a j))
    (Finset.mem_univ i)).trans ha
  exact (Nat.le_mul_of_pos_left _ (hd i)).trans hi

/-- Slack coordinate identifies a degree simplex with a symmetric power. -/
def simplexEquivSym {ι : Type*} [Fintype ι] (t : ℕ) :
    WeightedExponents ι (fun _ => 1) t ≃ Sym (Option ι) t := by
  classical
  refine (Equiv.mk
    (fun a => (⟨Option.elim' (t - ∑ i, a.1 i) a.1, ?_⟩ :
      {b : Option ι → ℕ // ∑ i, b i = t}))
    (fun b => (⟨fun i => b.1 (some i), ?_⟩ : WeightedExponents ι (fun _ => 1) t))
    ?_ ?_).trans (Sym.equivNatSumOfFintype (Option ι) t).symm
  · simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some]
    have ha := a.2
    simp only [one_mul] at ha
    omega
  · have hb := b.2
    simp only [Fintype.sum_option] at hb
    simpa only [one_mul] using (Nat.le_add_left (∑ i, b.1 (some i)) (b.1 none)).trans_eq hb
  · intro a
    rfl
  · intro b
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have hb := b.2
      simp only [Fintype.sum_option] at hb
      change t - ∑ i, b.1 (some i) = b.1 none
      omega
    | some i => rfl

/-- Stars and bars for exponent vectors of bounded total degree. -/
theorem card_simplex {ι : Type*} [Fintype ι] (t : ℕ)
    [Fintype (WeightedExponents ι (fun _ => 1) t)] :
    Fintype.card (WeightedExponents ι (fun _ => 1) t) =
      (t + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  rw [Fintype.card_congr (simplexEquivSym t), Sym.card_sym_eq_choose]
  simp only [Fintype.card_option]
  have he : Fintype.card ι + 1 + t - 1 = Fintype.card ι + t := by omega
  rw [he, Nat.add_comm (Fintype.card ι) t, Nat.choose_symm_add]

/-- Dividing exponents coordinatewise by the positive weights has at most
`∏ d_i` preimages. This comparison preserves the exact degree product. -/
theorem card_simplex_le_weighted {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    [Fintype (WeightedExponents ι (fun _ => 1) t)]
    [Fintype (WeightedExponents ι d t)] :
    Fintype.card (WeightedExponents ι (fun _ => 1) t) ≤
      (∏ i, d i) * Fintype.card (WeightedExponents ι d t) := by
  classical
  let f (a : WeightedExponents ι (fun _ => 1) t) :
      WeightedExponents ι d t × (∀ i, Fin (d i)) :=
    (⟨fun i => a.1 i / d i, (Finset.sum_le_sum (fun i _ => Nat.mul_div_le (a.1 i) (d i))).trans
      (by simpa only [one_mul] using a.2)⟩,
     fun i => ⟨a.1 i % d i, Nat.mod_lt _ (hd i)⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    have hq := congrArg (fun z => z.1.1 i) hab
    have hr := congrArg (fun z => (z.2 i).val) hab
    dsimp [f] at hq hr
    calc
      a.1 i = a.1 i % d i + d i * (a.1 i / d i) := (Nat.mod_add_div _ _).symm
      _ = b.1 i % d i + d i * (b.1 i / d i) := by rw [hq, hr]
      _ = b.1 i := Nat.mod_add_div _ _
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, mul_comm] using hcard

end MultilinearRotationalCurvature.Bezout
