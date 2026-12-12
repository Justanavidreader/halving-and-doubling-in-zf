/- Paper reference: Halving-and-doubling.latex, §3.
One partial-assignment presentation combines bit and incidence coordinates. -/

import Halving.SupportSum
import Halving.CyclesProduct
import Halving.LocalityGeometry

/-!
# The single partial assignment presentation

A bit has one endpoint and an incidence entry has two. We check transport
of their union and of the restriction to all coordinates inside a given
label set. The same data projection constructs the HS names in this
presentation, without a change of forcing names across isomorphic orders.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality
open scoped Cardinal

namespace Halving.Cycles

noncomputable section
universe u

variable {I J B D : Type u} {h : I → ℕ} {t : J → ℕ}

/-- The permutation of the coordinate indices, ignoring the values stored there. -/
def moveCoord (g : Motion h t) (B : Type u) : Equiv.Perm (SumCoord I J B) :=
  Equiv.sumCongr (Equiv.prodCongr g.labels (Equiv.refl B)) (Equiv.prodCongr g.permI g.permS)

theorem endpts_move (g : Motion h t) (c : SumCoord I J B) :
    endpts I J B (moveCoord g B c) = g.labels '' endpts I J B c := by
  rcases c with ⟨l, b⟩ | ⟨i, s⟩
  · change {g.labels l} = g.labels '' {l}
    rw [Set.image_singleton]
  · change {g.labels (.inl i), g.labels (.inr s)} = g.labels '' {.inl i, .inr s}
    rw [Set.image_insert_eq, Set.image_singleton]

theorem sum_dom_iff (g : Motion h t) (p : SumData h t B) (c : SumCoord I J B) :
    moveCoord g B c ∈ (Motion.sumAction h t B g p).dom ↔ c ∈ p.dom := by
  rcases c with ⟨l, b⟩ | ⟨i, s⟩
  · change (Motion.sumAction h t B g p).val (.inl (g.labels l, b)) ≠ none ↔
      p.val (.inl (l, b)) ≠ none
    rw [g.sumAction_bit]
    rfl
  · change (Motion.sumAction h t B g p).val (.inr (g.permI i, g.permS s)) ≠ none ↔
      p.val (.inr (i, s)) ≠ none
    erw [g.sumAction_entry, ne_eq, Option.map_eq_none_iff]
    rfl

theorem sum_foot_move (g : Motion h t) (p : SumData h t B) :
    foot (endpts I J B) (Motion.sumAction h t B g p) = g.labels '' foot (endpts I J B) p := by
  ext l
  constructor
  · intro hl
    obtain ⟨a, ha, he⟩ := Set.mem_iUnion₂.mp hl
    obtain ⟨c, rfl⟩ := (moveCoord g B).surjective a
    rw [endpts_move] at he
    obtain ⟨m, hm, rfl⟩ := he
    exact ⟨m, Set.mem_iUnion₂.mpr ⟨c, (sum_dom_iff g p c).mp ha, hm⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨c, hc, he⟩ := Set.mem_iUnion₂.mp hm
    refine Set.mem_iUnion₂.mpr ⟨moveCoord g B c, (sum_dom_iff g p c).mpr hc, ?_⟩
    rw [endpts_move]
    exact Set.mem_image_of_mem _ he

theorem sum_cut_move (g : Motion h t) (X : Set (I ⊕ J)) (p : SumData h t B) :
    cut (endpts I J B) (g.labels '' X) (Motion.sumAction h t B g p) =
      Motion.sumAction h t B g (cut (endpts I J B) X p) := by
  let p' := cut (endpts I J B) X p
  let m := Motion.sumAction h t B g
  have hd : (cut (endpts I J B) (g.labels '' X) (m p)).dom = (m p').dom := by
    ext a
    obtain ⟨c, rfl⟩ := (moveCoord g B).surjective a
    rw [cut, PartialAssignment.dom_restrict, Set.mem_inter_iff, sum_dom_iff, sum_dom_iff,
      show p' = cut (endpts I J B) X p from rfl, cut,
      PartialAssignment.dom_restrict, Set.mem_inter_iff]
    change _ ∧ endpts I J B (moveCoord g B c) ⊆ g.labels '' X ↔ _ ∧ endpts I J B c ⊆ X
    rw [endpts_move, Set.image_subset_image_iff g.labels.injective]
  apply PartialAssignment.ext
  intro c
  by_cases hc : c ∈ (m p').dom
  · exact (PartialAssignment.agrees (le_cut _ _ (m p)) (hd.symm ▸ hc)).symm.trans
      (PartialAssignment.agrees (m.monotone (le_cut _ _ p)) hc)
  · have he : c ∉ (cut (endpts I J B) (g.labels '' X) (m p)).dom := hd.symm ▸ hc
    simp only [PartialAssignment.mem_dom, ne_eq, not_not] at he hc
    exact he.trans hc.symm

/-- Recover the two partial assignments from one on their disjoint union. -/
def sumProjection (B : Type u) [PartialOrder D] (d : Motion h t →* (D ≃o D)) :
    Projection B (Motion.sumProductAction B d) :=
  { data := fun p => splitData h t B p.1
    mono := fun _ _ e => (splitData h t B).monotone e.1
    lift := by
      intro p a ha
      refine ⟨((splitData h t B).symm a, p.2), ⟨?_, le_rfl⟩, (splitData h t B).apply_symm_apply a⟩
      exact (splitData h t B).symm.monotone ha |>.trans_eq
        ((splitData h t B).symm_apply_apply _)
    move := fun g p => g.splitData_sumAction p.1 }

/-- The actual cyclic witness in the presentation used for locality. -/
def sumCoordinates (B : Type u) [Uncountable B] [PartialOrder D] [OrderTop D]
    (d : Motion h t →* (D ≃o D)) (many : ∀ i, ¬Set.Countable {s | t s = h i}) :
    Coordinates (system (Motion.sumProductAction B d)) :=
  (sumProjection B d).coordinates many

/-- In particular, when there are ℵ₁ bit positions, each of the label names
is forced to be a subset of the checked ground ω₁. -/
theorem forces_label_subset_omegaOne (B : Type u) [Uncountable B] [PartialOrder D] [OrderTop D]
    (d : Motion h t →* (D ≃o D)) (many : ∀ i, ¬Set.Countable {s | t s = h i})
    (size : #B = ℵ₁) (l : I ⊕ J) :
    (system (Motion.sumProductAction B d)).Forces
      ![(sumCoordinates B d many).label l, SymmetricSystem.Name.check (Ordinal.omega 1).toZFSet]
      ⊤ (SetLanguage.subset 0 1) := by
  have he := (sumProjection B d).forces_label_subset l
  rw [size, Cardinal.ord_aleph] at he
  exact he

end
end Halving.Cycles
