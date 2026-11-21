/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BLSpectral

/-! Coordinate flags, admissibility cutoffs, and geometric separation. -/
noncomputable section
open Module MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace MultilinearRotationalCurvature

/-- The trailing coordinate flag: the first q coordinates vanish. -/
def trailingFlag (n q : ℕ) : Submodule ℝ (Space n) where
  carrier := {x | ∀ i : Fin n, i.val < q → x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

@[simp] theorem mem_trailingFlag {n q : ℕ} (x : Space n) :
    x ∈ trailingFlag n q ↔ ∀ i : Fin n, i.val < q → x i = 0 := Iff.rfl

@[simp] theorem trailingFlag_zero (n : ℕ) : trailingFlag n 0 = ⊤ := by ext x; simp

@[simp] theorem trailingFlag_full (n : ℕ) : trailingFlag n n = ⊥ := by
  ext x
  constructor
  · intro hx
    change x = 0
    ext i
    exact hx i i.isLt
  · intro hx
    have : x = 0 := hx
    simp [this]

/-- Row-space annihilation is exactly membership in the trailing flag. -/
theorem rowSpace_annihilator {r n : ℕ} (B : Space r →L[ℝ] Space n) (q : ℕ) :
    (Submodule.span ℝ (coordinateRow B '' rowPrefix n q)).dualCoannihilator =
      (trailingFlag n q).comap B.toLinearMap := by
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    exact h (coordinateRow B i) ⟨i, hi, rfl⟩
  · intro h f hf
    obtain ⟨i, hi, rfl⟩ := hf
    exact h i hi

/-- Prefix rank and intersection dimension are complementary in range B. -/
theorem rowRank_add_intersection {r n : ℕ} (B : Space r →L[ℝ] Space n)
    (hB : Function.Injective B) (q : ℕ) :
    rowRank B q + finrank ℝ ↥(B.range ⊓ trailingFlag n q) = r := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ (coordinateRow B '' rowPrefix n q))
  rw [rowSpace_annihilator, finrank_euclideanSpace_fin] at h
  have he : finrank ℝ ((trailingFlag n q).comap B.toLinearMap) =
      finrank ℝ ↥(B.range ⊓ trailingFlag n q) := by
    rw [← Submodule.map_comap_eq B.toLinearMap]
    exact (Submodule.equivMapOfInjective B.toLinearMap hB _).finrank_eq
  simpa only [rowRank, he] using h

/-- The dimension of a trailing flag is its number of remaining coordinates. -/
theorem finrank_trailingFlag (n q : ℕ) (hq : q ≤ n) :
    finrank ℝ (trailingFlag n q) = n-q := by
  classical
  let I := {i : Fin n // q ≤ i.val}
  let e : trailingFlag n q ≃ₗ[ℝ] (I → ℝ) := {
    toFun := fun x i => x.val i.val
    invFun := fun f => ⟨WithLp.toLp 2 (fun i => if h : q ≤ i.val then f ⟨i, h⟩ else 0), by
      intro i hi
      have h : ¬q ≤ i.val := by omega
      simp [h]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      ext i
      by_cases h : q ≤ i.val
      · simp [h]
      · simp only [dite_eq_right h]
        exact (x.prop i (by omega)).symm
    right_inv := by intro f; funext i; simp [i.prop]
    map_add' := by intro x y; funext i; rfl
    map_smul' := by intro c x; funext i; rfl }
  let f : Fin (n-q) ≃ I := {
    toFun := fun i => ⟨⟨q+i.val, by omega⟩, by change q ≤ q+i.val; omega⟩
    invFun := fun i => ⟨i.val.val-q, by omega⟩
    left_inv := by intro i; apply Fin.ext; dsimp; omega
    right_inv := by intro i; apply Subtype.ext; apply Fin.ext; dsimp; omega }
  rw [e.finrank_eq, Module.finrank_pi]
  exact (Fintype.card_congr f).symm.trans (Fintype.card_fin _)

/-- The closed-ball near-plane condition implies the manuscript's strict
open-ball condition, with its original tolerance. -/
theorem closed_near_implies_open_near {r n : ℕ}
    (B : Space r →L[ℝ] Space n) (v : Space n) (ε : ℝ) (hε : 0 < ε)
    (V : Submodule ℝ (Space n))
    (h : ∃ x : Space r, ‖x‖ ≤ ε ∧ Metric.infDist (v+B x) (V : Set (Space n)) ≤ ε/2) :
    ∃ x : Space r, ‖x‖ < ε ∧ Metric.infDist (v+B x) (V : Set (Space n)) < ε := by
  obtain ⟨x, hx, hdist⟩ := h
  let O : Set (Space r) := {y | Metric.infDist (v+B y) (V : Set (Space n)) < ε}
  have ho : IsOpen O := isOpen_lt
    ((Metric.continuous_infDist_pt _).comp (continuous_const.add B.continuous)) continuous_const
  have hxO : x ∈ O := by dsimp [O]; linarith
  have hxcl : x ∈ closure (Metric.ball (0 : Space r) ε) := by
    rw [closure_ball _ hε.ne']
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  obtain ⟨y, hyO, hyball⟩ := mem_closure_iff.mp hxcl O ho hxO
  exact ⟨y, by simpa only [Metric.mem_ball, dist_zero_right] using hyball, hyO⟩

/-- The robust closed-ball near-flag test at the center parameter. -/
def nearFlag {r n : ℕ} (v : Space n) (B : Space r →L[ℝ] Space n) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ x : Space r, ‖x‖ ≤ ε ∧
    Metric.infDist (v+B x) (trailingFlag n q : Set (Space n)) ≤ ε/2

/-- Earlier flags are larger. -/
theorem trailingFlag_antitone (n : ℕ) : Antitone (trailingFlag n) := by
  intro i j hij x hx k hk
  exact hx k (lt_of_lt_of_le hk hij)

/-- The near-flag test holds at every prefix preceding an active prefix. -/
theorem nearFlag_mono {r n : ℕ} (v : Space n) (B : Space r →L[ℝ] Space n) (ε : ℝ)
    {q j : ℕ} (hq : q ≤ j) (h : nearFlag v B ε j) : nearFlag v B ε q := by
  obtain ⟨x, hx, hd⟩ := h
  exact ⟨x, hx, (Metric.infDist_le_infDist_of_subset (trailingFlag_antitone n hq)
    ⟨0, (trailingFlag n j).zero_mem⟩).trans hd⟩

/-- Admissibility at the zero subspace rules out every near plane there. -/
theorem admissible_not_near_zero {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D : BLParameters (n := n) r) (hD : BLAdmissible r p D)
    (k : Fin m) : ¬nearFlag (D.1 k) (D.2.1 k) D.2.2 n := by
  classical
  rcases hD with ⟨hε, _, _, hdim⟩
  intro hnear
  have hopen := closed_near_implies_open_near (D.2.1 k) (D.1 k) D.2.2 hε
    (⊥ : Submodule ℝ (Space n)) (by simpa only [nearFlag, trailingFlag_full] using hnear)
  let f (j : Fin m) : ℝ := if ∃ x : Space (r j), ‖x‖ < D.2.2 ∧
      Metric.infDist (D.1 j + D.2.1 j x) ((⊥ : Submodule ℝ (Space n)) : Set (Space n)) < D.2.2
      then p j * (1 + (finrank ℝ ↥((D.2.1 j).range ⊓ (⊥ : Submodule ℝ (Space n))) : ℝ)) else 0
  have hz : (∑ j, f j) ≤ 0 := by
    simpa only [finrank_bot, Nat.cast_zero] using hdim (⊥ : Submodule ℝ (Space n))
  have hk := Finset.single_le_sum (s := Finset.univ) (f := f)
    (fun j _ => by have hpj := hp j; dsimp [f]; split_ifs <;> positivity) (Finset.mem_univ k)
  have hpk : p k ≤ f k := by
    dsimp [f]
    split_ifs with h
    · have hd : (0 : ℝ) ≤ (finrank ℝ ↥((D.2.1 k).range ⊓ (⊥ : Submodule ℝ (Space n))) : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [hp k]
    · exact (h hopen).elim

  exact (not_le_of_gt (hp k)) (hpk.trans (hk.trans hz))

/-- The largest active prefix is a valid cutoff. Its successor is separated. -/
theorem exists_admissible_cutoff {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D : BLParameters (n := n) r) (hD : BLAdmissible r p D)
    (k : Fin m) :
    ∃ τ : Fin n, (∀ q ≤ n, nearFlag (D.1 k) (D.2.1 k) D.2.2 q ↔ q ≤ τ.val) ∧
      ∀ x : Space (r k), ‖x‖ ≤ D.2.2 → D.2.2/2 <
        Metric.infDist (D.1 k + D.2.1 k x) (trailingFlag n (τ.val+1) : Set (Space n)) := by
  classical
  have hε := hD.1
  have hzero : nearFlag (D.1 k) (D.2.1 k) D.2.2 0 := by
    refine ⟨0, by simpa using hε.le, ?_⟩
    rw [trailingFlag_zero]
    change Metric.infDist _ (Set.univ : Set (Space n)) ≤ D.2.2/2
    rw [Metric.infDist_zero_of_mem (Set.mem_univ _)]
    linarith
  have hn : ¬nearFlag (D.1 k) (D.2.1 k) D.2.2 n := admissible_not_near_zero r p hp D hD k
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    apply hn
    simpa only [hn0] using hzero
  let s := Finset.univ.filter (fun j : Fin n => nearFlag (D.1 k) (D.2.1 k) D.2.2 j.val)
  have hs : s.Nonempty := ⟨⟨0, hnpos⟩, by simp [s, hzero]⟩
  let τ : Fin n := s.max' hs
  have hτ : nearFlag (D.1 k) (D.2.1 k) D.2.2 τ.val :=
    (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hchar (q : ℕ) (hq : q ≤ n) : nearFlag (D.1 k) (D.2.1 k) D.2.2 q ↔ q ≤ τ.val := by
    constructor
    · intro h
      have hqn : q < n := lt_of_le_of_ne hq (by intro he; exact hn (he ▸ h))
      have hmem : (⟨q, hqn⟩ : Fin n) ∈ s := by simp [s, h]
      exact s.le_max' _ hmem
    · intro h
      exact nearFlag_mono _ _ _ h hτ
  refine ⟨τ, hchar, ?_⟩
  intro x hx
  by_contra hd
  have hnear : nearFlag (D.1 k) (D.2.1 k) D.2.2 (τ.val+1) := ⟨x, hx, le_of_not_gt hd⟩
  have := (hchar (τ.val+1) (by omega)).mp hnear
  omega

/-- Distance to a trailing flag is controlled by the anisotropic norm, with
exactly the singular factor at the flag boundary. -/
theorem infDist_trailingFlag_le_weighted_norm {n : ℕ} (lam : Fin n → ℝ)
    (horder : Antitone lam) (j : Fin n) (z : Space n) :
    Metric.infDist z (trailingFlag n (j.val+1) : Set (Space n)) ≤
      Real.exp (-lam j) * ‖WithLp.toLp 2 (fun i => Real.exp (lam i)*z i)‖ := by
  classical
  let y : Space n := WithLp.toLp 2 (fun i => if i.val < j.val+1 then 0 else z i)
  let w : Space n := WithLp.toLp 2 (fun i => Real.exp (lam i)*z i)
  let s := Real.exp (-lam j)
  have hs : 0 < s := Real.exp_pos _
  have hy : y ∈ trailingFlag n (j.val+1) := by
    intro i hi
    simp [y, hi]
  have hc (i : Fin n) : ‖(z-y) i‖ ≤ ‖(s • w) i‖ := by
    by_cases hi : i.val < j.val+1
    · have hij : i ≤ j := by omega
      have hex : 1 ≤ s * Real.exp (lam i) := by
        rw [show s = Real.exp (-lam j) from rfl, ← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith [horder hij])
      have hh := le_mul_of_one_le_left (abs_nonneg (z i)) hex
      simpa [y, w, hi, hij, PiLp.sub_apply, PiLp.smul_apply, abs_mul,
        abs_of_pos hs, abs_of_pos (Real.exp_pos (lam i)), mul_assoc] using hh
    · have hij : ¬i ≤ j := by omega
      have hz : (z-y) i = 0 := by simp [y, hij]
      rw [hz, norm_zero]
      exact norm_nonneg _
  have hnorm : ‖z-y‖ ≤ ‖s • w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc i)
  calc
    _ ≤ dist z y := Metric.infDist_le_dist_of_mem hy
    _ = ‖z-y‖ := dist_eq_norm _ _
    _ ≤ ‖s • w‖ := hnorm
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]

/-- An admissible cutoff supplies the exact separation hypothesis consumed
by layer cake, uniformly over all singular-value vectors at this center. -/
theorem admissible_cutoff_separation {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D : BLParameters (n := n) r) (hD : BLAdmissible r p D)
    (k : Fin m) : ∃ τ : Fin n,
      (∀ q ≤ n, nearFlag (D.1 k) (D.2.1 k) D.2.2 q ↔ q ≤ τ.val) ∧
      ∀ (lam : Fin n → ℝ), Antitone lam → ∀ x : Space (r k), ‖x‖ ≤ D.2.2 →
        min 1 (D.2.2/2) * Real.exp (lam τ) ≤
          anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x := by
  obtain ⟨τ, hchar, hsep⟩ := exists_admissible_cutoff r p hp D hD k
  refine ⟨τ, hchar, ?_⟩
  intro lam horder x hx
  have hd := (hsep x hx).le.trans
    (infDist_trailingFlag_le_weighted_norm lam horder τ (D.1 k + D.2.1 k x))
  have hh := mul_le_mul_of_nonneg_left hd (Real.exp_pos (lam τ)).le
  have hex : Real.exp (lam τ) * Real.exp (-lam τ) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, hex, one_mul] at hh
  change Real.exp (lam τ) * (D.2.2/2) ≤ anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x at hh
  exact (mul_le_mul_of_nonneg_right (min_le_right 1 (D.2.2/2)) (Real.exp_pos _).le).trans
    (by simpa only [mul_comm] using hh)

/-- Admissibility gives the precise weighted rank inequality for each active
prefix. This is the dimension hypothesis later used by the discrete bound. -/
theorem admissible_nearFlag_dimension {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D : BLParameters (n := n) r) (hD : BLAdmissible r p D)
    (q : ℕ) (hq : q ≤ n) :
    (∑ k, if nearFlag (D.1 k) (D.2.1 k) D.2.2 q then
      p k * (((r k : ℝ)+1) - (rowRank (D.2.1 k) q : ℝ)) else 0) ≤ (n : ℝ)-q := by
  classical
  let V := trailingFlag n q
  have hr (k : Fin m) : ((r k : ℝ)+1) - (rowRank (D.2.1 k) q : ℝ) =
      1 + (finrank ℝ ↥((D.2.1 k).range ⊓ V) : ℝ) := by
    have hh : (rowRank (D.2.1 k) q : ℝ) +
        (finrank ℝ ↥((D.2.1 k).range ⊓ V) : ℝ) = (r k : ℝ) := by
      exact_mod_cast rowRank_add_intersection (D.2.1 k) (hD.2.1 k) q
    linarith
  simp_rw [hr]
  have hflag : (finrank ℝ V : ℝ) = (n : ℝ)-q := by
    rw [finrank_trailingFlag n q hq, Nat.cast_sub hq]
  rw [← hflag]
  apply le_trans _ (hD.2.2.2 V)
  apply Finset.sum_le_sum
  intro k _
  by_cases h : nearFlag (D.1 k) (D.2.1 k) D.2.2 q
  · have hh := closed_near_implies_open_near (D.2.1 k) (D.1 k) D.2.2 hD.1 V h
    rw [ite_eq_left h, ite_eq_left hh]
  · rw [ite_eq_right h]
    have hpk := hp k
    split_ifs <;> positivity

/-- Simultaneous admissible cutoffs, with the rank inequality stated using
those cutoffs rather than the near-plane predicate. -/
theorem admissible_flag_cutoffs {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (D : BLParameters (n := n) r) (hD : BLAdmissible r p D) :
    ∃ τ : Fin m → Fin n,
      (∀ q ≤ n, (∑ k, if q ≤ (τ k).val then
        p k * (((r k : ℝ)+1) - (rowRank (D.2.1 k) q : ℝ)) else 0) ≤ (n : ℝ)-q) ∧
      ∀ k (lam : Fin n → ℝ), Antitone lam → ∀ x : Space (r k), ‖x‖ ≤ D.2.2 →
        min 1 (D.2.2/2) * Real.exp (lam (τ k)) ≤
          anisotropicAffineNorm (D.2.1 k) (D.1 k) lam x := by
  classical
  choose τ hchar hsep using fun k => admissible_cutoff_separation r p hp D hD k
  refine ⟨τ, ?_, hsep⟩
  intro q hq
  have h := admissible_nearFlag_dimension r p hp D hD q hq
  simpa only [fun k => hchar k q hq] using h

/-- Rotate the target data without changing its parameter radius. -/
def rotateParameters {n m : ℕ} (r : Fin m → ℕ)
    (U : Space n ≃ₗᵢ[ℝ] Space n) (D : BLParameters (n := n) r) : BLParameters (n := n) r :=
  (fun k => U (D.1 k), (fun k => U.toContinuousLinearEquiv.toContinuousLinearMap.comp (D.2.1 k)), D.2.2)

/-- Distance is invariant after pulling back a subspace by an orthogonal map. -/
theorem infDist_orthogonal_comap {n : ℕ} (U : Space n ≃ₗᵢ[ℝ] Space n)
    (V : Submodule ℝ (Space n)) (x : Space n) :
    Metric.infDist (U x) (V : Set (Space n)) =
      Metric.infDist x (V.comap U.toLinearEquiv.toLinearMap : Set (Space n)) := by
  have he : U '' (V.comap U.toLinearEquiv.toLinearMap : Set (Space n)) = V := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy; exact ⟨U.symm y, by simpa using hy, U.apply_symm_apply y⟩
  rw [← he, Metric.infDist_image U.isometry]

/-- Admissibility is preserved under arbitrary orthogonal target frames. -/
theorem admissible_rotate {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (U : Space n ≃ₗᵢ[ℝ] Space n) (D : BLParameters (n := n) r)
    (hD : BLAdmissible r p D) : BLAdmissible r p (rotateParameters r U D) := by
  rcases hD with ⟨hε, hB, hv, hdim⟩
  refine ⟨hε, fun k => U.injective.comp (hB k), ?_, ?_⟩
  · intro k hk
    obtain ⟨x, hx⟩ := hk
    exact hv k ⟨x, U.injective hx⟩
  · intro V
    let f := U.toLinearEquiv.toLinearMap
    have hf : f.range = ⊤ := LinearMap.range_eq_top.mpr U.surjective
    have hV : (V.comap f).map f = V := by rw [Submodule.map_comap_eq, hf, top_inf_eq]
    have hdimV : finrank ℝ (V.comap f) = finrank ℝ V := by
      have hh := (Submodule.equivMapOfInjective f U.injective (V.comap f)).finrank_eq
      exact hh.trans (congrArg (fun P : Submodule ℝ (Space n) => finrank ℝ P) hV)
    have hdimk (k : Fin m) :
        finrank ℝ ↥(((rotateParameters r U D).2.1 k).range ⊓ V) =
          finrank ℝ ↥((D.2.1 k).range ⊓ V.comap f) := by
      have hmap : ((D.2.1 k).range ⊓ V.comap f).map f =
          ((rotateParameters r U D).2.1 k).range ⊓ V := by
        rw [Submodule.map_inf f U.injective, hV]
        change (D.2.1 k).toLinearMap.range.map f ⊓ V =
          (f.comp (D.2.1 k).toLinearMap).range ⊓ V
        rw [LinearMap.range_comp]
      exact hmap ▸ ((Submodule.equivMapOfInjective f U.injective _).finrank_eq).symm
    have htest (k : Fin m) :
        (∃ x : Space (r k), ‖x‖ < (rotateParameters r U D).2.2 ∧
          Metric.infDist ((rotateParameters r U D).1 k + (rotateParameters r U D).2.1 k x)
            (V : Set (Space n)) < (rotateParameters r U D).2.2) ↔
        (∃ x : Space (r k), ‖x‖ < D.2.2 ∧
          Metric.infDist (D.1 k + D.2.1 k x) (V.comap f : Set (Space n)) < D.2.2) := by
      change (∃ x : Space (r k), ‖x‖ < D.2.2 ∧
        Metric.infDist (U (D.1 k) + U (D.2.1 k x)) (V : Set (Space n)) < D.2.2) ↔ _
      simp only [← U.map_add, infDist_orthogonal_comap, f]
    have h := hdim (V.comap f)
    rw [hdimV] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [htest, hdimk]

/-- Full cutoff interface in an arbitrary orthogonal frame. The separation
factor is positive, the cutoffs obey the weighted dimension condition, and
the lower kernel bound is ready for the layer-cake theorem. -/
theorem admissible_orthogonal_cutoffs {n m : ℕ} (r : Fin m → ℕ) (p : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (U : Space n ≃ₗᵢ[ℝ] Space n)
    (D : BLParameters (n := n) r) (hD : BLAdmissible r p D) :
    ∃ (τ : Fin m → Fin n) (a : ℝ), 0 < a ∧ a ≤ 1 ∧
      (∀ q ≤ n, (∑ k, if q ≤ (τ k).val then
        p k * (((r k : ℝ)+1) - (rowRank ((rotateParameters r U D).2.1 k) q : ℝ)) else 0)
          ≤ (n : ℝ)-q) ∧
      ∀ k (lam : Fin n → ℝ), Antitone lam → ∀ x : Space (r k), ‖x‖ ≤ D.2.2 →
        a * Real.exp (lam (τ k)) ≤ anisotropicAffineNorm
          ((rotateParameters r U D).2.1 k) ((rotateParameters r U D).1 k) lam x := by
  obtain ⟨τ, hdim, hsep⟩ := admissible_flag_cutoffs r p hp (rotateParameters r U D)
    (admissible_rotate r p U D hD)
  refine ⟨τ, min 1 (D.2.2/2), lt_min zero_lt_one (half_pos hD.1), min_le_left _ _, hdim, hsep⟩

end MultilinearRotationalCurvature
