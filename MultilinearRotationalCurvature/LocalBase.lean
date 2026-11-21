/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.LocalFrames
import MultilinearRotationalCurvature.BLGeometry

/-! Base-point data for the final proof of localTheorem. -/
noncomputable section
open Module
open scoped BigOperators
namespace MultilinearRotationalCurvature

def localBLExponent {n m : ℕ} (π : Fin m → Space n × Space n → ℝ)
    (x : Space n) (y : Fin m → Space n) (q : Fin m → ℝ) (k : Fin m) : ℝ :=
  q k / ((curvatureDimension (π k) x (y k) : ℝ) + 1)

def frameMixedMap {n r : ℕ} (π : Space n × Space n → ℝ)
    (x y : Space n) (U : Space r →ₗᵢ[ℝ] Space n) : Space r →L[ℝ] Space n :=
  (fderiv ℝ (fun z => xNormal π x z) y).comp U.toContinuousLinearMap

structure LocalBaseData {n m : ℕ} (π : Fin m → Space n × Space n → ℝ)
    (x : Space n) (y : Fin m → Space n) (q : Fin m → ℝ) where
  r : Fin m → ℕ
  frame : (k : Fin m) → Space (r k) →ₗᵢ[ℝ] Space n
  tangent : ∀ k z, frame k z ∈ (yDifferential (π k) x (y k)).ker
  dimension : ∀ k, curvatureDimension (π k) x (y k) = r k + 1
  ε : ℝ
  ε_pos : 0 < ε
  admissible : BLAdmissible r (localBLExponent π x y q)
    ((fun k => xNormal (π k) x (y k)),
      (fun k => frameMixedMap (π k) x (y k) (frame k)), ε)

theorem exists_localBaseData {n m : ℕ} (π : Fin m → Space n × Space n → ℝ)
    (x : Space n) (y : Fin m → Space n) (q : Fin m → ℝ)
    (h : LocalHypotheses π x y q) : Nonempty (LocalBaseData π x y q) := by
  classical
  have hf (k : Fin m) := exists_curvature_frame
    (yDifferential (π k) x (y k)) (xNormal (π k) x (y k))
    (mixedDifferential (π k) x (y k)) (h.1 k).2.2
  choose r U hU hB hv hL hd using hf
  let B := fun k => frameMixedMap (π k) x (y k) (U k)
  let b := fun k => xNormal (π k) x (y k)
  let p := localBLExponent π x y q
  have hp (k : Fin m) : 0 ≤ p k := by
    apply (div_pos (h.2.1 k) (by positivity)).le
  have hbase (V : Submodule ℝ (Space n)) :
      (∑ k, if b k ∈ V then p k *
        (finrank ℝ ↥((Submodule.span ℝ {b k} ⊔ (B k).range) ⊓ V) : ℝ) else 0) ≤
        (finrank ℝ V : ℝ) := by
    convert h.2.2.2 V using 1
    apply Finset.sum_congr rfl
    intro k _
    have he : localCurvatureSpace (π k) x (y k) =
        Submodule.span ℝ {b k} ⊔ (B k).range := hL k
    exact congrArg (fun S : Submodule ℝ (Space n) => if b k ∈ V then
      p k * (finrank ℝ ↥(S ⊓ V) : ℝ) else 0) he.symm
  obtain ⟨ε, hε, hwiggle⟩ := wiggleRoomProposition B b p hp hv hbase
  refine ⟨⟨r, U, hU, hd, ε, hε, ?_⟩⟩
  exact ⟨hε, hB, hv, hwiggle⟩

theorem localBLExponent_pos {n m : ℕ} (π : Fin m → Space n × Space n → ℝ)
    (x : Space n) (y : Fin m → Space n) (q : Fin m → ℝ)
    (hq : ∀ k, 0 < q k) (k : Fin m) : 0 < localBLExponent π x y q k :=
  div_pos (hq k) (by positivity)

theorem LocalBaseData.scaling {n m : ℕ} {π : Fin m → Space n × Space n → ℝ}
    {x : Space n} {y : Fin m → Space n} {q : Fin m → ℝ}
    (D : LocalBaseData π x y q) (h : LocalHypotheses π x y q) :
    ∑ k, localBLExponent π x y q k * ((D.r k : ℝ) + 1) = n := by
  convert h.2.2.1 using 1
  apply Finset.sum_congr rfl
  intro k _
  unfold localBLExponent
  rw [D.dimension k]
  push_cast
  ring

end MultilinearRotationalCurvature
