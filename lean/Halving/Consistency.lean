/- Paper reference: Halving-and-doubling.latex, §8.
The first-order consistency reduction assumes coherent local edges on a dense set. -/

import Halving.MotionTest
import Halving.CyclesSum
import Halving.Graph

/-!
# From the product to first-order consistency

The negative argument needs only the marker part of the geometry.
For the separation result the extra positive input is the construction of
coherent lists of local edges on a dense set below each infinite name.
The last theorem is conditional on this input.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Halving.Forcing

open Halving.Support Halving.Cycles
noncomputable section

universe u
variable {I J D : Type u} {h : I → ℕ} {t : J → ℕ} [PartialOrder D] [OrderTop D]
variable {d : Motion h t →* (D ≃o D)}

theorem MarkerGeometry.test (G : MarkerGeometry d) (B : Type u) [Uncountable B]
    (large : LargeLevels t) (unbounded : ∀ n, ∃ i, n < h i)
    (many : ∀ i, ¬ Set.Countable {s | t s = h i}) :
    (sumCoordinates B d many).names.RotationTest ⊤ :=
  G.rotationTest large unbounded (Motion.sumAction h t B) (splitData h t B)
    (fun g c => Motion.splitData_sumAction g c) (sumCoordinates B d many)

theorem MarkerGeometry.forces_neg (G : MarkerGeometry d) (B : Type u) [Uncountable B]
    (large : LargeLevels t) (unbounded : ∀ n, ∃ i, n < h i)
    (many : ∀ i, ¬ Set.Countable {s | t s = h i}) :
    (system (Motion.sumProductAction B d)).Forces Fin.elim0 ⊤ universalDoubling.neg :=
  (sumCoordinates B d many).names.forces_not_doubling (G.test B large unbounded many) unbounded

theorem MarkerGeometry.consistent_of_local_edges (G : MarkerGeometry d)
    (B : Type u) [Uncountable B] (large : LargeLevels t)
    (unbounded : ∀ n, ∃ i, n < h i) (many : ∀ i, ¬ Set.Countable {s | t s = h i})
    {p : SumData h t B × D} (pos : HasLocalEdges (system (Motion.sumProductAction B d)) p) :
    Consistent separationTheory := by
  let S := system (Motion.sumProductAction B d)
  apply S.consistent_of_forces p
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact S.forces_ZF p φ hφ
  · rcases hφ with rfl | rfl
    · exact forces_halving pos
    · exact S.atomic.forceFormula_mono le_top (G.forces_neg B large unbounded many)

end
end Halving.Forcing
