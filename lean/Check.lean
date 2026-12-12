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

-- The statements must also be read: an axiom-free implication may have hypotheses.
#check Halving.Cycles.Example.consistent_oneWitness
#print axioms Halving.Cycles.Example.consistent_oneWitness
#check Halving.Forcing.MarkerGeometry.consistent_of_local_edges
#print axioms Halving.Forcing.MarkerGeometry.consistent_of_local_edges
#check Halving.Forcing.consistent_of_orbitFamilies
#print axioms Halving.Forcing.consistent_of_orbitFamilies

-- Compare the ground diagram construction and the scope of the alternative bridge.
#check Halving.Diagrams.diagram_lemma_countable_stages
#print axioms Halving.Diagrams.diagram_geometry
#check Halving.Diagrams.Levels.localGeometry_not_hasOrbitFamilies
#print axioms Halving.Diagrams.Levels.localGeometry_not_hasOrbitFamilies

-- Direct condition approach. Read the hypotheses of the reduction.
#check Halving.Model.product_with_negative
#check Halving.Model.Diagrams.consistent_of_tables
#print axioms Halving.Model.Diagrams.consistent_of_tables
#print axioms Halving.ConditionCodes.edge_dense
#print axioms Halving.ConditionCodes.even_card
