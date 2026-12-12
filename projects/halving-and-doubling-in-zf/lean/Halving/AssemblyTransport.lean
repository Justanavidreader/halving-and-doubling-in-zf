/- Paper reference: Halving-and-doubling.latex, §7.
Motion of fibre tables transports the corresponding tests on names. -/

import Halving.Assembly
import Halving.LocalityTransport

/-!
# Relabelling the matching tables

A support motion acts on the diagram cone and pulls a first-coordinate
filter back to another filter in the presentation. The induced transport
of ideal fibres suffices to establish covariance of the name tests.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient
open Halving.Locality

namespace Halving.Forcing

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}
  {G : Geometry S L} {base : D} {X : S.Name}

/-- Moving a matching on the canonical fibres moves every positive test
on representatives, even if the two sides used different placements. -/
def LocalTables.covariantOfTransport (A : LocalTables G base X) (hG : G.Equivariant)
    (H : Subgroup Γ) (hH : H ∈ S.filter) (fixed : ∀ g ∈ H, g • X = X)
    (hb : ∀ g ∈ H, G.onD g base = base)
    (pull : ∀ g, ∀ hg : g ∈ H, ∀ i : A.Index,
      ∃ j : A.Index, ∃ hF : G.Carries (A.filter j) (A.filter i) g,
        let T := G.transport hG hF (hb g hg) (fixed g hg) (nameRank X.raw)
          A.input A.input A.cone A.cone
        ∀ I x y, A.table j I x y ↔
          A.table i (T.diag '' I) (T.canonical I x) (T.canonical I y)) :
    A.Covariant where
  support := H
  small := hH
  fixed := fixed
  base_fixed := hb
  pull g hg i := by
    obtain ⟨j, hF, h⟩ := pull g hg i
    let T := G.transport hG hF (hb g hg) (fixed g hg) (nameRank X.raw)
      A.input A.input A.cone A.cone
    exact ⟨j, fun d => (hF d).mpr, fun r x y =>
      (T.test_iff (A.table j) (A.table i) h r x y).mp⟩

end
end Halving.Forcing
