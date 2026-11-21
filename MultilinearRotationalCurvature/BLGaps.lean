/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLUniform

/-! Singular-value gap identities for the discrete BL bound. -/
noncomputable section
open Module MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MultilinearRotationalCurvature

theorem prefix_sum_succ {n : ℕ} (f : Fin n → ℝ) (q : Fin n) :
    (∑ i, if i.val < q.val+1 then f i else 0) =
      (∑ i, if i.val < q.val then f i else 0) + f q := by
  classical
  have he (i : Fin n) : (if i.val < q.val+1 then f i else 0) =
      (if i.val < q.val then f i else 0) + (if i=q then f i else 0) := by
    by_cases h : i = q
    · subst i; simp
    · have hv : i.val ≠ q.val := fun he => h (Fin.ext he)
      by_cases hi : i.val < q.val
      · have hi' : i.val < q.val+1 := by omega
        simp [h, hi, hi']
      · have hi' : ¬i.val < q.val+1 := by omega
        simp [h, hi, hi']
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

/-- Adjacent singular-value gaps, with a zero final gap. -/
def singularGap {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then lam i - lam ⟨i.val+1, h⟩ else 0

theorem singularGap_nonneg {n : ℕ} (lam : Fin n → ℝ) (horder : Antitone lam)
    (i : Fin n) : 0 ≤ singularGap lam i := by
  dsimp [singularGap]
  split_ifs with h
  · exact sub_nonneg.mpr (horder (show i ≤ (⟨i.val+1, h⟩ : Fin n) from by change i.val ≤ i.val+1; omega))
  · exact le_rfl

/-- Telescoping the gaps up to a prescribed coordinate. -/
theorem prefix_singularGap {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (j : Fin n) :
    (∑ i, if i.val < j.val then singularGap lam i else 0) = lam ⟨0, hn⟩ - lam j := by
  have aux : ∀ q (hq : q < n),
      (∑ i, if i.val < q then singularGap lam i else 0) = lam ⟨0, hn⟩ - lam ⟨q, hq⟩ := by
    intro q
    induction q with
    | zero => intro hq; simp
    | succ q ih =>
      intro hq
      let i : Fin n := ⟨q, by omega⟩
      have hp := prefix_sum_succ (singularGap lam) i
      have hg : singularGap lam i = lam i - lam ⟨q+1, hq⟩ := by
        dsimp [singularGap, i]
        rw [dite_eq_left hq]
      rw [hp, ih i.isLt, hg]
      dsimp [i]
      ring
  exact aux j.val j.isLt

/-- Coefficient expressing the leading singular exponent from the gaps. -/
def gapMeanWeight {n : ℕ} (i : Fin n) : ℝ := ((n-1-i.val : ℕ) : ℝ)/n

theorem gapMeanWeight_mul {n : ℕ} (hn : 0 < n) (i : Fin n) :
    gapMeanWeight i * n = (n : ℝ) - (i.val+1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp [gapMeanWeight]
  rw [div_mul_cancel₀ _ hn']
  have he : n-1-i.val = n-(i.val+1) := by omega
  rw [he, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

/-- Determinant normalization expresses the first exponent as a weighted
sum of nonnegative adjacent gaps. -/
theorem zero_sum_first_eq_gap_sum {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hsum : ∑ i, lam i = 0) :
    lam ⟨0, hn⟩ = ∑ i, gapMeanWeight i * singularGap lam i := by
  classical
  have hcount (i : Fin n) : (∑ j : Fin n, if i.val < j.val then singularGap lam i else 0) =
      ((n-1-i.val : ℕ) : ℝ)*singularGap lam i := by
    have hf : Finset.univ.filter (fun j : Fin n => i.val < j.val) = Finset.Ioi i := by
      ext j
      simp
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hf, Fin.card_Ioi]
  have htotal : (n : ℝ)*lam ⟨0, hn⟩ =
      ∑ i, ((n-1-i.val : ℕ) : ℝ)*singularGap lam i := by
    have hh : (∑ j : Fin n, (lam ⟨0, hn⟩-lam j)) =
        ∑ j : Fin n, ∑ i, if i.val < j.val then singularGap lam i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      exact (prefix_singularGap hn lam j).symm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum, sub_zero, Finset.sum_comm] at hh
    simpa only [hcount] using hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ hn'
  rw [htotal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [gapMeanWeight]
  rw [← mul_assoc, mul_div_cancel₀ _ hn']

/-- Generic rank-weighted endpoint exponent before rewriting into gaps. -/
def rankEndpoint {n : ℕ} (c : ℕ → ℝ) (lam : Fin n → ℝ) (d : ℝ) (j : Fin n) : ℝ :=
  -(∑ i, if i.val < j.val then (c (i.val+1)-c i.val)*lam i else 0) - (d-c j.val)*lam j

/-- Discrete summation by parts for each flag endpoint. -/
theorem rankEndpoint_eq_prefix_gaps {n : ℕ} (hn : 0 < n)
    (c : ℕ → ℝ) (hc : c 0 = 0) (lam : Fin n → ℝ) (d : ℝ) (j : Fin n) :
    rankEndpoint c lam d j = -d*lam ⟨0, hn⟩ +
      ∑ i, if i.val < j.val then (d-c (i.val+1))*singularGap lam i else 0 := by
  classical
  have aux : ∀ q (hq : q < n), rankEndpoint c lam d ⟨q, hq⟩ = -d*lam ⟨0, hn⟩ +
      ∑ i, if i.val < q then (d-c (i.val+1))*singularGap lam i else 0 := by
    intro q
    induction q with
    | zero => intro hq; simp [rankEndpoint, hc]
    | succ q ih =>
      intro hq
      let i : Fin n := ⟨q, by omega⟩
      have hw := prefix_sum_succ (fun i : Fin n => (c (i.val+1)-c i.val)*lam i) i
      have hg := prefix_sum_succ (fun i : Fin n => (d-c (i.val+1))*singularGap lam i) i
      have hgap : singularGap lam i = lam i-lam ⟨q+1, hq⟩ := by
        dsimp [singularGap, i]
        rw [dite_eq_left hq]
      have hih := ih i.isLt
      dsimp [rankEndpoint] at hih ⊢
      rw [hw, hg, hgap]
      dsimp [i] at *
      linear_combination hih
  exact aux j.val j.isLt

/-- Exact coefficient form consumed by discreteBLBound. -/
theorem rankEndpoint_eq_gap_exponent {n : ℕ} (hn : 0 < n)
    (c : ℕ → ℝ) (hc : c 0 = 0) (lam : Fin n → ℝ) (hsum : ∑ i, lam i = 0)
    (d : ℝ) (j : Fin n) :
    rankEndpoint c lam d j = ∑ i,
      (if i.val < j.val then d-c (i.val+1)-gapMeanWeight i*d else -gapMeanWeight i*d)*
        singularGap lam i := by
  classical
  rw [rankEndpoint_eq_prefix_gaps hn c hc lam d j, zero_sum_first_eq_gap_sum hn lam hsum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

/-- The finite endpoint sums are controlled by the already proved discrete
BL argument, with all cutoff and dimension hypotheses verified explicitly. -/
theorem flag_sums_product_le {n m : ℕ} (hn : 0 < n)
    (p d : Fin m → ℝ) (c : Fin m → ℕ → ℝ) (τ : Fin m → Fin n)
    (hp : ∀ k, 0 ≤ p k) (hc0 : ∀ k, c k 0 = 0)
    (hc : ∀ k q, c k q ≤ d k) (hscale : ∑ k, p k*d k = n)
    (hdim : ∀ q ≤ n, (∑ k, if q ≤ (τ k).val then p k*(d k-c k q) else 0) ≤ (n : ℝ)-q)
    (lam : Fin n → ℝ) (horder : Antitone lam) (hsum : ∑ i, lam i = 0) :
    (∏ k, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ k),
      Real.exp (rankEndpoint (c k) lam (d k) j)) ^ p k) ≤
        ∏ k, (n : ℝ) ^ p k := by
  classical
  have hdim' (i : Fin n) : (∑ k, if i.val+1 ≤ (τ k).val then
      p k*(d k-c k (i.val+1)) else 0) ≤ gapMeanWeight i*n := by
    rw [gapMeanWeight_mul hn i]
    simpa only [Nat.cast_add, Nat.cast_one] using hdim (i.val+1) (by omega)
  have hsel (k : Fin m) (j i : Fin n) (h : i.val < (min j (τ k)).val) : i.val+1 ≤ (τ k).val := by
    have hh : min j (τ k) ≤ τ k := min_le_right _ _
    omega
  have hd := discreteBLBound p d (fun k (i : Fin n) => c k (i.val+1))
    gapMeanWeight (singularGap lam) (n : ℝ)
    (fun k (i : Fin n) => i.val+1 ≤ (τ k).val)
    (fun k (j i : Fin n) => i.val < (min j (τ k)).val)
    hp (singularGap_nonneg lam horder) (fun k i => hc k (i.val+1)) hsel hscale hdim'
  have he (k : Fin m) (j : Fin n) :=
    rankEndpoint_eq_gap_exponent hn (c k) (hc0 k) lam hsum (d k) (min j (τ k))
  simp_rw [← he] at hd
  simp only [Fintype.card_fin] at hd
  apply le_trans _ hd
  apply Finset.prod_le_prod₀
    (fun k _ => Real.rpow_nonneg (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (p k))
  intro k _
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) _ (hp k)
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ k),
        Real.exp (rankEndpoint (c k) lam (d k) (min j (τ k))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [min_eq_left (Finset.mem_filter.mp hj).2]
    _ ≤ ∑ j : Fin n, Real.exp (rankEndpoint (c k) lam (d k) (min j (τ k))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => (Real.exp_pos _).le)

@[simp] theorem rowRank_zero {r n : ℕ} (B : Space r →L[ℝ] Space n) : rowRank B 0 = 0 := by
  have hp : rowPrefix n 0 = ∅ := by ext i; simp [rowPrefix]
  have hs : Submodule.span ℝ (coordinateRow B '' rowPrefix n 0) = ⊥ := by rw [hp]; simp
  exact (congrArg (fun P : Submodule ℝ (Module.Dual ℝ (Space r)) => finrank ℝ P) hs).trans (by simp)

/-- The normalized weighted kernel product is bounded on a neighborhood of
each admissible center, uniformly in the singular exponents. -/
theorem local_normalized_kernel_product {n m : ℕ} (hn : 0 < n)
    (r : Fin m → ℕ) (p : Fin m → ℝ) (hp : ∀ k, 0 < p k)
    (hscale : ∑ k, p k*((r k : ℝ)+1) = n)
    (D₀ : BLParameters (n := n) r) (hD : BLAdmissible r p D₀) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ D : BLParameters (n := n) r in 𝓝 D₀,
      ∀ (lam : Fin n → ℝ), Antitone lam → (∑ i, lam i) = 0 →
        (∏ k, (∫ x in Metric.closedBall 0 D.2.2,
          (anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) ^ (-((r k : ℝ)+1))) ^ p k) ≤ L := by
  classical
  obtain ⟨τ, M, hM, hdim, hlocal⟩ := local_uniform_layercake r p hp D₀ hD
  let L := (∏ k, (M k) ^ p k) * ∏ k, (n : ℝ) ^ p k
  have hL : 0 < L := mul_pos
    (Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hM k) _)
    (Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  refine ⟨L, hL, ?_⟩
  filter_upwards [hlocal] with D hbound
  intro lam horder hsum
  let c : Fin m → ℕ → ℝ := fun k q => (rowRank (D₀.2.1 k) q : ℝ)
  let S : Fin m → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ τ k),
    Real.exp (rankEndpoint (c k) lam ((r k : ℝ)+1) j)
  have hc0 (k : Fin m) : c k 0 = 0 := by simp [c]
  have hc (k : Fin m) (q : ℕ) : c k q ≤ (r k : ℝ)+1 := by
    have hh := rowRank_add_intersection (D₀.2.1 k) (hD.2.1 k) q
    have hr : rowRank (D₀.2.1 k) q ≤ r k := by omega
    have hr' : (rowRank (D₀.2.1 k) q : ℝ) ≤ r k := by exact_mod_cast hr
    dsimp [c]
    linarith
  have hdisc : (∏ k, S k ^ p k) ≤ ∏ k, (n : ℝ) ^ p k :=
    flag_sums_product_le hn p (fun k => (r k : ℝ)+1) c τ (fun k => (hp k).le)
      hc0 hc hscale hdim lam horder hsum
  have hS (k : Fin m) : 0 ≤ S k := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hI (k : Fin m) : 0 ≤ ∫ x in Metric.closedBall 0 D.2.2,
      (anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) ^ (-((r k : ℝ)+1)) :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hIk (k : Fin m) : (∫ x in Metric.closedBall 0 D.2.2,
      (anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x) ^ (-((r k : ℝ)+1))) ≤ M k*S k :=
    hbound k lam horder
  calc
    _ ≤ ∏ k, (M k*S k)^p k := Finset.prod_le_prod₀
      (fun k _ => Real.rpow_nonneg (hI k) _) (fun k _ => Real.rpow_le_rpow (hI k) (hIk k) (hp k).le)
    _ = (∏ k, (M k)^p k) * ∏ k, (S k)^p k := by
      simp_rw [Real.mul_rpow (hM _).le (hS _)]
      exact Finset.prod_mul_distrib
    _ ≤ L := mul_le_mul_of_nonneg_left hdisc
      (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hM k).le _)

end MultilinearRotationalCurvature
