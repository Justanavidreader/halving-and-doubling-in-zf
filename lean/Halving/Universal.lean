/- Paper reference: Halving-and-doubling.latex, §§5–7.
The two obligations from the diagram construction are separated here.
The copying clauses supply multiplicities. Transport supplies one fixed
support for the resulting set of ordered edges. -/

import Halving.Prepared
import Halving.ConditionParityStep

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Codes Halving.Locality Halving.Locality.Geometry
open Halving.Forcing Halving.Cycles.Example

namespace Halving.Model.Diagrams
noncomputable section

variable {A : Diagrams} {X : A.model.Name}

namespace Prepared
variable (U : A.Prepared X)

/-- The concrete diagram positions needed by Lemma 5. -/
def HasCopies : Prop :=
  ∀ J : U.ideal, (⊤ : Set.Iic U.base) ∉ J →
    ∃ W : Type, Uncountable W ∧ ∃ c : (U.row J).ReplacementGeometry W W,
       c.markersRoot = U.z.markerCut (U.row J).scope

/-- Transport of the chosen edge test between diagrams. This permits
different choices of the minimal scope for two isomorphic ideals. -/
def Transport : Prop :=
  ∀ g, ∀ hg : g ∈ U.support, ∀ J, ∀ {d a b}, (U.chart J).edge d a b →
    let e := A.geometry.coneIso (U.fixed_base g hg)
    let J' := imageIdeal e J
    ∃ a' b', A.geometry.RelatedAt X (nameRank X.raw) (A.geometry.onR g d)
        (e (U.chart J).scope) (U.chart J').scope (g • a) a' ∧
      A.geometry.RelatedAt X (nameRank X.raw) (A.geometry.onR g d)
        (e (U.chart J).scope) (U.chart J').scope (g • b) b' ∧
      (U.chart J').edge (A.geometry.onR g d) a' b'

def charts (move : U.Transport) : ConditionCharts A.geometry U.base X where
  local_input := U.local_input
  cone := U.cone
  equivariant := A.C.localGeometry_equivariant Bit A.small A.laws.merges pools pools
  chart := U.chart
  support := U.support
  small := U.small
  fixed := U.fixed_input
  base_fixed := U.fixed_base
  move := move

/-- A proper ideal never needs the infinitude assumption at the root. -/
theorem covers_proper (copies : U.HasCopies) (J : U.ideal)
    (proper : (⊤ : Set.Iic U.base) ∉ J) (d₀ : Data) : (U.chart J).Covers d₀ := by
  obtain ⟨W,hW,c,hc⟩ := copies J proper
  let _ : Uncountable W := hW
  apply (U.row J).conditionChart_covers bits WellOrderingRel WellOrderingRel J rfl
    (U.minimum J).mem rfl
  intro q _ _ H _
  exact U.z.good_proper (U.z.exceptions_subset U.pins) Bit A.small A.laws.merges
    pools pools (U.row J) c hc U.local_old U.fixed_spin bits H WellOrderingRel q

/-- Assemble the two cases once the root represents arbitrarily many points. -/
theorem covers (copies : U.HasCopies) (move : U.Transport)
    {p : Data} (rich : A.geometry.Rich X p U.base) :
    (U.charts move).tables.Covers p := by
  apply (U.charts move).tables_cover U.chains
  intro J
  by_cases top : (⊤ : Set.Iic U.base) ∈ J
  · exact U.covers_top rich J (Set.eq_univ_of_forall fun _ => J.lower le_top top)
  · exact U.covers_proper copies J top p

/-- Move a stable member of a proper ideal to its chosen scope and copy
it there. A later enlargement can keep that diagram in the support. -/
theorem enlarge (copies : U.HasCopies) {p : Data}
    (hi : A.model.Forces ![X] (p,U.base) infiniteSet) :
    ∃ e ≤ p, ∃ s ≤ U.base, A.geometry.Rich X e s := by
  have dense := A.C.localGeometry_dense Bit A.small A.laws.merges pools pools A.many
  rcases A.geometry.rich_or_proper dense U.local_input U.cone U.chains hi with
    h|⟨e,he,J,proper,r,x,hx⟩
  · exact ⟨p,le_rfl,U.base,le_rfl,h⟩
  obtain ⟨y,hy,_⟩ := hx.related U.local_input U.cone (U.minimum J).mem
  obtain ⟨W,hW,c,_⟩ := copies J proper
  let _ : Uncountable W := hW
  obtain ⟨u,hu,hr⟩ := c.rich_below rfl hy
  exact ⟨u,hu.trans he,(U.minimumScope J).val,(U.minimumScope J).property,hr⟩

end Prepared

variable (A)

/-- Only two operations are used for an arbitrary input name. First
choose a support with a large enough set of local representatives. Then
take a new step below it and assemble the tests on the new cone. -/
theorem tables_of_steps
    (copies : ∀ {X : A.model.Name} (U : A.Prepared X), U.HasCopies)
    (move : ∀ {X : A.model.Name} (U : A.Prepared X), U.Transport) :
    A.CoveredTables ⊤ := by
  rintro X ⟨d,r⟩ _ hi
  obtain ⟨U,hU⟩ := A.prepare X r
  have hs : (d,U.base) ≤ (d,r) := ⟨le_rfl,hU⟩
  obtain ⟨e,he,t,ht,hrich⟩ := U.enlarge (copies U) (A.model.atomic.forceFormula_mono hs hi)
  obtain ⟨V,hV⟩ := A.prepare X t
  exact ⟨(e,V.base), ⟨he,hV.trans (ht.trans hU)⟩, (V.charts (move V)).tables,
    V.covers (copies V) (move V) (A.geometry.rich_mono hV hrich)⟩

end
end Halving.Model.Diagrams
