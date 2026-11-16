/-
Copyright (c) 2026 Alex Rose. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Rose
-/
import MyPaper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Enforced axiom policy

This is a default Lake build target. Unlike `#print axioms`, these commands
fail the build when a dependency is outside the stated policy.

The final theorem uses the standard logical axioms and the explicitly adopted
Gressman criterion. Every declaration in the imported `MyPaper` namespace is
checked against that allowlist; selected geometric results have a stricter
policy allowing only the standard logical axioms.
-/

open Lean Elab Command in
elab "assert_exact_axioms " decl:ident " [" expected:ident,* "]" : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let expectedNames ← expected.getElems.mapM fun n =>
    liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let actual ← Lean.collectAxioms name
  let unexpected := actual.filter fun n => !expectedNames.contains n
  let missing := expectedNames.filter fun n => !actual.contains n
  unless unexpected.isEmpty && missing.isEmpty do
    throwError "Axiom policy failed for {name}: unexpected {unexpected}; missing {missing}"

assert_exact_axioms MyPaper.localTheorem
  [propext, Classical.choice, Quot.sound, MyPaper.External.gressman_sufficiency]

assert_exact_axioms MyPaper.local_surfaceTestingCondition
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.wiggleRoomProposition
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.discreteBLBound
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.blInequalityLemma
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.surface_area_identity
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.geometricBound_lintegral
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.algebraic_volume_bound
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.integralBoundLemma
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.AreaFormula.euclidean_area_formula
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.singularValues_isometric_restriction_le
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.ManifoldGraph.regular_level_graph_area
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.Bezout.bezout_nonsingular_real
  [propext, Classical.choice, Quot.sound]
assert_exact_axioms MyPaper.Crofton.crofton_regular_level_unitBall
  [propext, Classical.choice, Quot.sound]

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound,
    ``MyPaper.External.gressman_sufficiency]
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if (`MyPaper).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      let unexpected := axioms.filter fun n => !allowed.contains n
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {name}: {unexpected}"

#check MyPaper.localTheorem
#print axioms MyPaper.localTheorem
