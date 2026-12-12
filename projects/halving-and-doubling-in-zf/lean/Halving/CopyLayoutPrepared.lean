/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
The diagram lemma supplies the uncountable copy families for each proper ideal. -/

import Halving.CopyLayout
import Halving.Universal

open Halving.Cycles.Example Halving.Diagrams Halving.Diagrams.Levels

namespace Halving.Model.Diagrams.Prepared

variable {A : Diagrams} {X : A.model.Name} (U : A.Prepared X)

/-- Every proper ideal of a prepared row has both concrete copy tests. -/
theorem hasCopies : U.HasCopies := by
  intro J proper
  have large : Uncountable Schedule.BigStage :=
    Cardinal.aleph0_lt_mk_iff.mp (by rw [Schedule.big_card]; exact Cardinal.aleph0_lt_continuum)
  let copies := U.z.replacementGeometry Bit A.laws A.small pools pools (U.row J)
    U.pins U.local_old (U.minimum J) J.lower J.directed proper
  exact ⟨Schedule.BigStage, large, copies, rfl⟩

end Halving.Model.Diagrams.Prepared
