/- Paper reference: Halving-and-doubling.latex, §§7.1–7.2.
After moving a chart, its edge can be read at the selected scope of the image ideal. -/

import Halving.ConditionAssemblyCodes
import Halving.ConditionEdgesTransport
import Halving.RowLinkScope

open OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes.Row

noncomputable section

universe u

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ} [PartialOrder D] [Group G]
  {L : Set I} {m : ℕ} {base : D} {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)} (a a' : Row F R m)

variable (b : Cut ↪ B)
  (r : Code h m (system (Motion.sumProductAction B d)).Name →
    Code h m (system (Motion.sumProductAction B d)).Name → Prop)
  (s : (Code h m (system (Motion.sumProductAction B d)).Name ×
    Code h m (system (Motion.sumProductAction B d)).Name) →
    (Code h m (system (Motion.sumProductAction B d)).Name ×
      Code h m (system (Motion.sumProductAction B d)).Name) → Prop)
  [IsWellOrder _ s]

/-- First transport the edge to the moved scope, then read it at the
chart's selected scope on the image ideal. Neither step refines the
transported data condition. -/
theorem conditionChart_move (γ : Motion h t) (e : SumData h t B ≃o SumData h t B)
    (links : ∀ H : Set a.K, ∃ H' : Set a'.K,
      ∃ T : ConditionCodes.Link (a.codes b H) (a'.codes b H') e,
        ∀ {p x y}, T.rel p x y → y = γ • x)
    (ha' : a'.scope ∈ a'.J) {w : Set.Iic base} (hw : w ∈ a'.J) (low : R.low m w)
    {p : SumData h t B} {x y : (system (Motion.sumProductAction B d)).Name}
    (edge : a.ChartEdge b r s p x y) :
    ∃ x' y', F.RelatedAt a'.input a'.rank (e p) a'.scope w (γ • x) x' ∧
      F.RelatedAt a'.input a'.rank (e p) a'.scope w (γ • y) y' ∧
      (a'.atScope w low).ChartEdge b r s (e p) x' y' := by
  obtain ⟨H, he⟩ := edge
  obtain ⟨H', T, ht⟩ := links H
  obtain ⟨hx, hy⟩ := (a.codes b H).edge_live r s he
  obtain ⟨x', hx'⟩ := T.forth hx
  obtain ⟨y', hy'⟩ := T.forth hy
  have moved := (T.edge_iff r s hx' hy').mp he
  let U := a'.linkScope b H' ha' hw low
  obtain ⟨v, hv⟩ := U.forth (T.lives hx').2
  obtain ⟨z, hz⟩ := U.forth (T.lives hy').2
  have hv' : F.RelatedAt a'.input a'.rank (e p) a'.scope w x' v := hv.2.2
  have hz' : F.RelatedAt a'.input a'.rank (e p) a'.scope w y' z := hz.2.2
  rw [ht hx'] at hv'
  rw [ht hy'] at hz'
  exact ⟨v, z, hv', hz', H', (U.edge_iff r s hv hz).mp moved⟩

end

end Halving.Codes.Row
