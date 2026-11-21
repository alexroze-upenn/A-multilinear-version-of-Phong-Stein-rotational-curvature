/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MultilinearRotationalCurvature.BezoutLocal
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open scoped Topology
namespace MultilinearRotationalCurvature.Bezout

/-- A real polynomial vanishing near one point is the zero polynomial. -/
theorem polynomial_eq_zero_of_eventually {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (a : EuclideanSpace ℝ ι)
    (hp : (fun y : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => y i) p) =ᶠ[𝓝 a]
      fun _ => 0) : p = 0 := by
  have ha : AnalyticOnNhd ℝ
      (fun y : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => y i) p) Set.univ :=
    AnalyticOnNhd.eval_continuousLinearMap' (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)
      (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) p
  have he := ha.eq_of_eventuallyEq analyticOnNhd_const hp
  apply MvPolynomial.funext
  intro x
  have h := congrFun he (WithLp.toLp 2 x)
  simpa using h

end MultilinearRotationalCurvature.Bezout
