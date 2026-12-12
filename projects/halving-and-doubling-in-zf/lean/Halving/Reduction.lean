/- Paper reference: Halving-and-doubling.latex, §7.2, (8).
The filter-based sufficient hypothesis fails for the actual diagrams, as proved in
SupportObstruction. -/

import Halving.Consistency
import Halving.AssemblyOrbits
import Halving.SupportGeometry

/-!
# Scope of the formalized reduction

This theorem puts the two halves of the argument in the *same* symmetric
system. This was a first attempt at a ground interpretation of the proof.
The extra uniformity demanded by HasOrbitFamilies is too strong:
Halving.Diagrams.Levels.localGeometry_not_hasOrbitFamilies in
SupportObstruction.lean proves that the hypothesis fails for the
intended product. This file documents the implication for comparison.
The direct condition-level approach uses Consistency.lean instead.
-/

namespace Halving.Forcing
open OAI.PartitionConsistency
open Halving.Support Halving.Locality
open scoped Cardinal

universe u v w
variable {I J D : Type u} {h : I → ℕ} {t : J → ℕ}
  [PartialOrder D] [OrderTop D] {d : Motion h t →* (D ≃o D)}

theorem consistent_of_orbitFamilies
    (B : Type u) [Uncountable B] (markers : MarkerGeometry d)
    (large : LargeLevels t) (unbounded : ∀ n, ∃ i, n < h i)
    (many : ∀ i, ¬ Set.Countable {s | t s = h i})
    {p : SumData h t B × D}
    {G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ J)}
    {N : Type v} [AddAction (Rotation h) N]
    (tables : HasOrbitFamilies.{u,v,w} G p h N) :
    Consistent separationTheory :=
  markers.consistent_of_local_edges B large unbounded many (hasLocalEdges_of_orbitFamilies tables)

end Halving.Forcing
