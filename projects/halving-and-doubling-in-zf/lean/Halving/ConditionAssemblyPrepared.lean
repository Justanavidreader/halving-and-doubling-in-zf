/- Paper reference: Halving-and-doubling.latex, §§7.1–7.2.
The chosen chart on the transported ideal reads the same oriented edge. -/

import Halving.Prepared
import Halving.ChartRowMotion
import Halving.ConditionAssemblyMove

open OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles.Example Halving.Diagrams.Levels
open Halving.Locality Halving.Support Halving.Codes Halving.Forcing

namespace Halving.Model.Diagrams.Prepared

noncomputable section

variable {A : Diagrams} {X : A.model.Name} (U : A.Prepared X)

/-- Read a selected chart with its marker level expressed in the source
chart's code type. -/
private abbrev rowAtMarker (J : U.ideal) {m : ℕ} (hm : U.m J = m) :
    Row A.geometry U.layout m :=
  U.z.rowAtLevel Bit A.small A.laws.merges pools pools A.laws.joins U.pins U.fixed
    A.laws.thin.loopBound U.library (U.minimum J) hm

private theorem chartEdge_at_marker (J : U.ideal) {m : ℕ} (hm : U.m J = m)
    {d : Data} {a b : A.model.Name} :
    (U.rowAtMarker J hm).ChartEdge bits WellOrderingRel WellOrderingRel d a b ↔
      (U.chart J).edge d a b := by
  subst m
  rfl

/-- The chart pairing transports under the support of the larger diagram
even when the selected scope of the image ideal is a different diagram. -/
theorem conditionChart_move (g : Motion level level) (hg : g ∈ U.support) (J : U.ideal)
    {d : Data} {a b : A.model.Name} (hedge : (U.chart J).edge d a b) :
    let e := A.geometry.coneIso (U.fixed_base g hg)
    let J' := imageIdeal e J
    ∃ a' b', A.geometry.RelatedAt X (nameRank X.raw) (A.geometry.onR g d)
        (e (U.chart J).scope) (U.chart J').scope (g • a) a' ∧
      A.geometry.RelatedAt X (nameRank X.raw) (A.geometry.onR g d)
        (e (U.chart J).scope) (U.chart J').scope (g • b) b' ∧
      (U.chart J').edge (A.geometry.onR g d) a' b' := by
  dsimp only
  rw [U.z.rowConeIso_eq hg Bit A.small A.laws.merges pools pools]
  let J' := U.z.rowMovedIdeal hg J
  let moved := U.z.rowMoved hg U.pins Bit A.small A.laws.merges pools pools U.fixed
    A.laws.joins A.laws.thin.loopBound U.library (U.minimum J)
  have hm : U.m J' = U.m J := U.z.selected_movedLevel hg U.pins U.library J
  have low : U.layout.low (U.m J) (U.minimumScope J') := (U.rowAtMarker J' hm).low
  have links (H : Set (U.row J).K) :
      ∃ H' : Set moved.K, ∃ T : ConditionCodes.Link ((U.row J).codes bits H)
        (moved.codes bits H') (Motion.sumAction level level Bit g),
        ∀ {p x y}, T.rel p x y → y = g • x := by
    let T := U.z.row_linkMotion hg U.pins Bit A.small A.laws.merges pools pools U.fixed
      A.laws.joins A.laws.thin.loopBound U.library (U.minimum J) bits H
    refine ⟨_, T, ?_⟩
    intro p x y h
    exact ((U.z.row_linkMotion_rel hg U.pins Bit A.small A.laws.merges pools pools U.fixed
      A.laws.joins A.laws.thin.loopBound U.library (U.minimum J) bits H p x y).mp h).2
  have hmem : moved.scope ∈ moved.J := (U.z.rowMovedScope_minimum hg (U.minimum J)).mem
  obtain ⟨a', b', ha, hb, ht⟩ := (U.row J).conditionChart_move moved bits
    WellOrderingRel WellOrderingRel g (Motion.sumAction level level Bit g)
    links hmem (U.minimum J').mem low hedge
  have target : moved.atScope (U.minimumScope J') low = U.rowAtMarker J' hm := rfl
  rw [target] at ht
  exact ⟨a', b', ha, hb, (U.chartEdge_at_marker J' hm).mp ht⟩

end

end Halving.Model.Diagrams.Prepared
