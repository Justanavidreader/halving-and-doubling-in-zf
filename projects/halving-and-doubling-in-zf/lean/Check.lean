import Halving
import Lean.Util.CollectAxioms

/- Run `lake env lean Check.lean` after `lake build` in the Lean project.
   This audits transitive kernel axiom dependencies, not the hypotheses of a theorem. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let theorems := env.constants.fold (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ => if (`Halving).isPrefixOf name then names.push name else names
    | _ => names
  if theorems.isEmpty then
    throwError "No Halving theorem declarations found; audit did not run"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in theorems do
    for ax in (← Lean.collectAxioms name) do
      unless allowed.contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
  logInfo m!"Audited {theorems.size} Halving theorem declarations; only allowed axioms occur."

-- Start with the final statement and verify the two halves concern the same system.
#check Halving.Model.separation
#print axioms Halving.Model.separation
#check Halving.Model.Diagrams.forces_halving
#print axioms Halving.Model.Diagrams.forces_halving
#check Halving.Model.Diagrams.forces_not_doubling
#print axioms Halving.Model.Diagrams.forces_not_doubling

-- Auxiliary checks. The diagram variant with countable stages is separate.
#check Halving.Diagrams.diagram_geometry
#print axioms Halving.Diagrams.diagram_geometry
#print axioms Halving.Diagrams.diagram_lemma_countable_stages
#print axioms Halving.Cycles.Example.consistent_oneWitness
#print axioms Halving.ConditionCodes.edge_dense
#print axioms Halving.ConditionCodes.even_card

-- This failure explains why the final proof works with individual conditions.
#print axioms Halving.Diagrams.Levels.localGeometry_not_hasOrbitFamilies

-- The CH strengthening and the direct answer to MathOverflow 516973.
#check Halving.Model.full_consistency
#print axioms Halving.Model.full_consistency
#check Halving.Model.not_provable
#print axioms Halving.Model.not_provable
#check Halving.Model.exists_countable_model
#print axioms Halving.Model.exists_countable_model
