/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.AlgebraicVarietyDefs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
Elementary cases of the nonsingular real Bézout bound. This file deliberately
does not import `External.Bezout`: none of its proofs use that assumption.
-/
noncomputable section
open scoped BigOperators ENNReal
namespace MultilinearRotationalCurvature.Bezout

theorem system_contDiff {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) : ContDiff ℝ 1 (polynomialSystem P) := by
  have h (p : MvPolynomial (Fin N) ℝ) :
      ContDiff ℝ 1 (fun x : Space N => MvPolynomial.eval (fun j => x j) p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Space N => a))
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp => simpa using hp.mul (contDiff_piLp_apply 2 (i := i))
  exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr (fun i => h (P i)))

/-- A constant equation makes a full-rank Jacobian impossible, regardless of
the value of the equation or whether the point is a zero. -/
theorem degree_pos_of_surjective {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) (x : Space N)
    (hx : Function.Surjective (fderiv ℝ (polynomialSystem P) x)) (i : ι) :
    0 < (P i).totalDegree := by
  classical
  by_contra h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h)
  have hd := (system_contDiff P).differentiable (by norm_num)
  have he : (fun y : Space N => (polynomialSystem P y) i) =
      fun _ => (P i).coeff 0 := by
    funext y
    change MvPolynomial.eval (fun j => y j) (P i) = _
    simpa only [MvPolynomial.eval_C] using
      congrArg (MvPolynomial.eval (fun j => y j)) hc
  have ha := ((EuclideanSpace.proj i).hasFDerivAt.comp x hd.differentiableAt.hasFDerivAt)
  have hz : (EuclideanSpace.proj i).comp (fderiv ℝ (polynomialSystem P) x) = 0 := by
    have hb := hasFDerivAt_const (𝕜 := ℝ) ((P i).coeff 0) x
    change HasFDerivAt (fun y : Space N => (polynomialSystem P y) i) _ x at ha
    rw [he] at ha
    exact ha.unique hb
  obtain ⟨v, hv⟩ := hx (EuclideanSpace.basisFun ι ℝ i)
  have hv' := congrArg (fun A : Space N →L[ℝ] ℝ => A v) hz
  simp [ContinuousLinearMap.comp_apply, hv, EuclideanSpace.basisFun_apply] at hv'

/-- The product-zero case of Bézout holds in every dimension. -/
theorem bound_of_degreeProduct_eq_zero {N : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin N) ℝ) (hP : degreeProduct P = 0) :
    ({x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) := by
  have hs : {x : Space N | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp : 0 < degreeProduct P := Finset.prod_pos fun i _ =>
      degree_pos_of_surjective P x hx.2 i
    omega
  simp [hs]

/-- The empty square system has at most one solution (the unique point of ℝ⁰). -/
theorem bound_dimension_zero {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 0) (P : ι → MvPolynomial (Fin 0) ℝ) :
    ({x : Space 0 | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) := by
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
  simp only [degreeProduct, Finset.prod_empty, Finset.univ_eq_empty, Nat.cast_one]
  exact Set.encard_le_one_iff_subsingleton.mpr (fun _ _ _ _ => Subsingleton.elim _ _)

/-- Passing from one variable written as an `MvPolynomial` to an ordinary
polynomial does not increase its degree. -/
theorem univariate_degree_le (p : MvPolynomial (Fin 1) ℝ) :
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  change p.totalDegree < (Finsupp.single (0 : Fin 1) k).sum (fun _ n => n)
  rwa [Finsupp.sum_single_index (h := fun (_ : Fin 1) (n : ℕ) => n) rfl]

/-- The full Bézout bound for one equation in one variable. -/
theorem bound_dimension_one {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 1) (P : ι → MvPolynomial (Fin 1) ℝ) :
    ({x : Space 1 | polynomialSystem P x = 0 ∧
      Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard ≤
        (degreeProduct P : ℕ∞) := by
  classical
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hι
  have : Unique ι := ⟨⟨i⟩, hi⟩
  have hi' : (default : ι) = i := Subsingleton.elim _ _
  let p := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) (P i)
  by_cases hp : P i = 0
  · apply bound_of_degreeProduct_eq_zero
    simp [degreeProduct, hi', hp]
  have hp' : p ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective (by simpa [p] using h)
  have hinj : Function.Injective (fun x : Space 1 => x 0) := by
    intro x y h
    ext j
    simpa [Subsingleton.elim j (0 : Fin 1)] using h
  have hs : (fun x : Space 1 => x 0) ''
      {x : Space 1 | polynomialSystem P x = 0 ∧
        Function.Surjective (fderiv ℝ (polynomialSystem P) x)} ⊆
      (p.roots.toFinset : Set ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp']
    have hz := congrArg (fun y : EuclideanSpace ℝ ι => y i) hx.1
    change MvPolynomial.eval (fun j => x j) (P i) = 0 at hz
    change p.eval (x 0) = 0
    exact (MvPolynomial.eval₂_uniqueAlgEquiv (f := P i) (φ := RingHom.id ℝ)
      (a := fun j => x j)).trans hz
  calc
    _ = ((fun x : Space 1 => x 0) ''
        {x : Space 1 | polynomialSystem P x = 0 ∧
          Function.Surjective (fderiv ℝ (polynomialSystem P) x)}).encard :=
      (hinj.encard_image _).symm
    _ ≤ (p.roots.toFinset : Set ℝ).encard := Set.encard_mono hs
    _ = (p.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (p.natDegree : ℕ∞) := by
      exact_mod_cast (p.roots.toFinset_card_le.trans p.card_roots')
    _ ≤ ((P i).totalDegree : ℕ∞) := by exact_mod_cast univariate_degree_le (P i)
    _ = _ := by
      simp [degreeProduct, hi']

end MultilinearRotationalCurvature.Bezout
