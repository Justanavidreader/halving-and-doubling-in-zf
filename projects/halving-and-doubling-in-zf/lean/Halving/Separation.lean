/- Paper reference: Halving-and-doubling.latex, Theorem 1 and §§6.3–8.
This is the direct proof using conditions in the first factor. For each
individual infinite input name, choose the two successive diagrams, enlarge
the starting support, and convert the local edge tests into a symmetric name.
The preliminary construction with a family of ambient filters is not used. -/

import Halving.CopyLayoutPrepared
import Halving.ConditionAssemblyPrepared

open OAI.PartitionConsistency

namespace Halving.Model
namespace Diagrams

variable (A : Diagrams)

/-- Lemmas 5–7 supply both inputs to the graph construction. -/
theorem tables : A.CoveredTables ⊤ :=
  A.tables_of_steps (fun U => U.hasCopies) (fun U => U.conditionChart_move)

/-- In this same product system the halving assertion holds at all ranks. -/
theorem forces_halving : A.model.Forces Fin.elim0 ⊤ universalHalving :=
  Halving.Forcing.forces_halving
    (Forcing.hasLocalEdges_of_conditionTables (G := A.geometry)
      ⟨A.C.localGeometry_dense Cycles.Example.Bit A.small A.laws.merges pools pools
        A.many, A.tables⟩)

/-- The negative result and the universal quantifier concern one interpretation. -/
theorem forces_separation : ∀ φ ∈ separationTheory, A.model.Forces Fin.elim0 ⊤ φ := by
  intro φ hφ
  rcases hφ with hφ | rfl | rfl
  · exact A.forces_ZF ⊤ φ hφ
  · exact A.forces_halving
  · exact A.forces_not_doubling

include A in
theorem consistent : Consistent separationTheory :=
  A.model.consistent_of_forces ⊤ A.forces_separation

end Diagrams

/-- Syntactic consistency from the continuum-sized diagram construction. -/
theorem separation : Consistent separationTheory :=
  (Classical.choice exists_diagrams).consistent
end Halving.Model
