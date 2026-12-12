/- Paper reference: Halving-and-doubling.latex, §7.2, (8).
This alternative assumes uniform tests on actual filters, an assumption ruled out in
SupportObstruction. -/

import Halving.AssemblyTransport
import Halving.OrbitsPositive

/-!
# Graph assembly from the rotation and copying data

The presentations for all first filters use the same ground orders.
The hypothesis of transport concerns individual names and root and
marker readings. The matching, its covariance and its coherence on
arbitrary pairs of names are consequences.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient
open Halving.Locality Halving.Support

namespace Halving.Forcing

noncomputable section
universe u v w

variable {ι L Γ D I : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

/-- Data for the construction at one input name and one base diagram.
The last field asks for a witness in the first forcing for each positive
test on two fixed representatives. -/
structure OrbitFamilies (G : Geometry S L) (base : D) (X : S.Name)
    (h : I → ℕ) (N : Type v) [AddAction (Rotation h) N] where
  Index : Type w
  filter : Index → GenericFilter (Data Val)
  input : G.Local base X
  cone : G.InCone base
  local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ
  orders : GroundOrders h N
  rotations : ∀ i, RotationTables.{u,v,u,u+1,u,u} h N
    (G.representation (filter i) input cone)
  inputs : ∀ i, RotationTables.Inputs.{u,v,u,u+1,u,u,u,u,u+1,u,u,u,0} (rotations i)
  equivariant : G.Equivariant
  support : Subgroup Γ
  small : support ∈ S.filter
  fixed : ∀ g ∈ support, g • X = X
  base_fixed : ∀ g ∈ support, G.onD g base = base
  pull : ∀ g, ∀ hg : g ∈ support, ∀ i : Index,
    ∃ j : Index, ∃ hF : G.Carries (filter j) (filter i) g,
      RotationTables.Related (rotations j) (rotations i)
        (G.transport equivariant hF (base_fixed g hg) (fixed g hg) (nameRank X.raw)
          input input cone cone)
  witness : ∀ i r x y, (G.localNames (filter i) (nameRank X.raw) input cone).test
      ((rotations i).table orders) r x y → ∃ d : Data Val, d ∈ filter i ∧
      ∀ j, d ∈ filter j → (G.localNames (filter j) (nameRank X.raw) input cone).test
        ((rotations j).table orders) r x y

variable {G : Geometry S L} {base : D} {X : S.Name}
  {h : I → ℕ} {N : Type v} [AddAction (Rotation h) N]

namespace OrbitFamilies

variable (B : OrbitFamilies G base X h N)

/-- Multiplicity and the common order give the matching on every fibre. -/
def tables : LocalTables G base X where
  Index := B.Index
  filter := B.filter
  input := B.input
  cone := B.cone
  local_dense := B.local_dense
  table i := (B.rotations i).table B.orders
  valid i := (B.rotations i).valid B.orders (B.inputs i)
  witness := B.witness

/-- The diagonal code calculation, followed by transport to the local
name quotients, gives covariance of the tests. -/
def covariance : B.tables.Covariant :=
  B.tables.covariantOfTransport B.equivariant B.support B.small B.fixed B.base_fixed (by
    intro g hg i
    obtain ⟨j, hF, related⟩ := B.pull g hg i
    exact ⟨j, hF, RotationTables.covariance B.orders _ _ _ related⟩)

abbrev Through := B.tables.Through

def family : EdgeFamily S := (B.tables.rule B.covariance).family

theorem coherent {d : Data Val} (through : B.Through d) : B.family.Coherent (d, base) X :=
  B.tables.coherent B.covariance through

theorem forces_matching [OrderTop (Data Val × D)] {d : Data Val} (through : B.Through d) :
    S.Forces ![X, B.family.graph] (d, base) matching :=
  B.family.forces_graph (B.coherent through)

end OrbitFamilies

/-- The remaining construction problem for the universal statement, phrased
in terms of local rotation data and first-coordinate witnesses. -/
def HasOrbitFamilies (G : Geometry S L) (p : Data Val × D) (h : I → ℕ)
    (N : Type v) [AddAction (Rotation h) N] : Prop :=
  ∀ (X : S.Name) (q : Data Val × D), q ≤ p → S.Forces ![X] q infiniteSet →
    ∃ r, r ≤ q ∧ ∃ B : OrbitFamilies.{u,v,w} G r.2 X h N, B.Through r.1

theorem hasLocalEdges_of_orbitFamilies {p : Data Val × D}
    (data : HasOrbitFamilies G p h N) : HasLocalEdges S p := by
  intro X q hq hi
  obtain ⟨r, hr, B, hB⟩ := data X q hq hi
  exact ⟨r, hr, B.family, B.coherent hB⟩

theorem forces_halving_of_orbitFamilies [OrderTop (Data Val × D)] {p : Data Val × D}
    (data : HasOrbitFamilies G p h N) : S.Forces Fin.elim0 p universalHalving :=
  forces_halving (hasLocalEdges_of_orbitFamilies data)

end
end Halving.Forcing
