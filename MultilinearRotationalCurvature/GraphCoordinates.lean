/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.GeometricQuotient
import MultilinearRotationalCurvature.PolynomialComplexity

/-! Euclidean graph coordinates and regular block systems. -/
noncomputable section
open Module
namespace MultilinearRotationalCurvature

def graphPair {N n : ℕ} (x : Space N) (y : Space n) : Space (N+n) :=
  WithLp.toLp 2 (Fin.append (fun i => x i) (fun i => y i))

def graphX (N n : ℕ) : Space (N+n) →L[ℝ] Space N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => z (Fin.castAdd n i))
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }

def graphY (N n : ℕ) : Space (N+n) →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => z (Fin.natAdd N i))
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }

@[simp] theorem graphX_pair {N n : ℕ} (x : Space N) (y : Space n) :
    graphX N n (graphPair x y) = x := by ext i; simp [graphX, graphPair]
@[simp] theorem graphY_pair {N n : ℕ} (x : Space N) (y : Space n) :
    graphY N n (graphPair x y) = y := by ext i; simp [graphY, graphPair]
@[simp] theorem graphPair_XY {N n : ℕ} (z : Space (N+n)) :
    graphPair (graphX N n z) (graphY N n z) = z := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [graphPair, graphX]
  · simp [graphPair, graphY]

@[simp] theorem graphPair_add {N n : ℕ} (x x' : Space N) (y y' : Space n) :
    graphPair (x+x') (y+y') = graphPair x y + graphPair x' y' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [graphPair]
  · simp [graphPair]

@[simp] theorem graphPair_smul {N n : ℕ} (t : ℝ) (x : Space N) (y : Space n) :
    graphPair (t • x) (t • y) = t • graphPair x y := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [graphPair]
  · simp [graphPair]

@[simp] theorem graphPair_zero (N n : ℕ) : graphPair (0 : Space N) (0 : Space n) = 0 := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [graphPair]

theorem graphXY_ext {N n : ℕ} {a b : Space (N+n)}
    (hx : graphX N n a = graphX N n b) (hy : graphY N n a = graphY N n b) : a=b := by
  rw [← graphPair_XY a, ← graphPair_XY b, hx, hy]

def graphInl (N n : ℕ) : Space N →L[ℝ] Space (N+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => graphPair x 0
      map_add' := by intros; simpa using graphPair_add _ _ (0 : Space n) 0
      map_smul' := by intros; simpa using graphPair_smul _ _ (0 : Space n) }

def graphInr (N n : ℕ) : Space n →L[ℝ] Space (N+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => graphPair 0 y
      map_add' := by intros; simpa using graphPair_add (0 : Space N) 0 _ _
      map_smul' := by intros; simpa using graphPair_smul _ (0 : Space N) _ }

theorem graphPair_norm_sq {N n : ℕ} (x : Space N) (y : Space n) :
    ‖graphPair x y‖^2 = ‖x‖^2+‖y‖^2 := by
  simp [PiLp.norm_sq_eq_of_L2, graphPair, Fin.sum_univ_add]

/-- Surjective diagonal blocks imply surjectivity of a block triangular map. -/
theorem block_triangular_surjective {N n q : ℕ}
    (L : Space (N+n) →L[ℝ] Space (q+n)) (S : Space N →L[ℝ] Space q)
    (T : Space n →L[ℝ] Space n) (hS : Function.Surjective S) (hT : Function.Surjective T)
    (hx : ∀ ξ, graphX q n (L (graphPair ξ 0)) = S ξ)
    (hzero : ∀ η, graphX q n (L (graphPair 0 η)) = 0)
    (hy : ∀ η, graphY q n (L (graphPair 0 η)) = T η) : Function.Surjective L := by
  intro b
  obtain ⟨ξ, hξ⟩ := hS (graphX q n b)
  obtain ⟨η, hη⟩ := hT (graphY q n b - graphY q n (L (graphPair ξ 0)))
  refine ⟨graphPair ξ η, ?_⟩
  have hp : graphPair ξ η = graphPair ξ (0 : Space n) + graphPair (0 : Space N) η := by
    rw [← graphPair_add]; simp
  apply graphXY_ext
  · rw [hp, map_add, map_add, hx, hzero, hξ, add_zero]
  · rw [hp, map_add, map_add, hy, hη]
    abel

end MultilinearRotationalCurvature
