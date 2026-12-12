/- Paper reference: Halving-and-doubling.latex, §4.
The cyclic point names carry a successor and a matching from one marker. -/

import Halving.CyclesMarker
import Halving.CyclesSuccessor
import Halving.CyclesSum

/-!
# The cyclic witness of Section 4

* `Halving.Cycles.marker_matching` is the matching on the coded pairs.
* `Halving.Cycles.sumCoordinates` constructs the family of hereditarily
  symmetric point names for the concrete first factor and any diagram action.
* `Halving.Cycles.Coordinates.forces_successor` verifies the internal
  permutation given by the invariant successor graph.
* `Halving.Cycles.Coordinates.forces_marker` verifies the oriented matching
  formula for an actual set graph in the symmetric forcing language.

The obstruction to internal embeddings is in `Halving.Witness` and
`Halving.MotionTest`. Its application in a concrete auxiliary system is
in `Halving.CyclesExample`.
-/
