/- Paper reference: Halving-and-doubling.latex, §5.2, (4).
Prefix coordinates give countable upper sections at minimal levels. -/

import Halving.IdealsGeometry
import Halving.DiagramsThin
import Halving.SupportLayout
import Halving.CodesTables

/-!
# Prefix coordinates for the actual diagram intervals

For a base with both coordinates nonempty, every extension has a genuine
diagram on each side. The two position maps give precisely the product of
prefix intervals. On a section of constant levels every such position is a
loop. This supplies the countability input to the coding argument.
-/

namespace Halving.Diagrams.Levels

open Halving.Support Halving.Codes

noncomputable section

universe u v w

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

namespace Diagram

open Classical in
/-- A position is only used when the named subdiagram exists. -/
def locate (r s : C.Diagram h) : C.Arrow r.level :=
  if a : r ≤ s then ((r.le_iff).mp a).choose else ⟨r.level, C.one _⟩

theorem sub_locate {r s : C.Diagram h} (a : r ≤ s) : r.sub (r.locate s) = s := by
  rw [locate, dite_eq_left a]
  exact ((r.le_iff).mp a).choose_spec

theorem locate_level {r s : C.Diagram h} (a : r ≤ s) : (r.locate s).dst = s.level :=
  congrArg level (sub_locate a)

theorem locate_order {r s z : C.Diagram h} (a : r ≤ s) (b : r ≤ z) :
    s ≤ z ↔ r.locate s ≤ r.locate z := by
  rw [← r.sub_le_iff, sub_locate a, sub_locate b]

end Diagram

variable (q : C.Pair h t) (hi : q.1 ≠ ⊤) (hj : q.2 ≠ ⊤)

/-- Remove the two artificial top conditions in a cone where neither occurs. -/
def diagrams (r : Set.Iic q) : C.Diagram h × C.Diagram t :=
  (r.val.1.untop (ne_top_of_le_ne_top hi r.property.1),
   r.val.2.untop (ne_top_of_le_ne_top hj r.property.2))

local notation "d" => diagrams q hi hj

theorem diagrams_coe (r : Set.Iic q) : (((d r).1, (d r).2) : C.Pair h t) = r.val :=
  Prod.ext (WithTop.coe_untop _ _) (WithTop.coe_untop _ _)

theorem diagrams_le (r s : Set.Iic q) : r ≤ s ↔ d r ≤ d s := by
  have e : (((d r).1, (d r).2) : C.Pair h t) ≤ (((d s).1, (d s).2) : C.Pair h t) ↔
      d r ≤ d s := and_congr WithTop.coe_le_coe WithTop.coe_le_coe
  rwa [diagrams_coe, diagrams_coe] at e

theorem diagrams_of_le {x : C.Diagram h} {y : C.Diagram t}
    (a : x ≤ (d ⊤).1) (b : y ≤ (d ⊤).2) : ∃ r : Set.Iic q, d r = (x,y) := by
  have le : ((x,y) : C.Pair h t) ≤ q :=
    (show ((x,y) : C.Pair h t) ≤ (((d ⊤).1, (d ⊤).2) : C.Pair h t) from
      ⟨WithTop.coe_le_coe.mpr a, WithTop.coe_le_coe.mpr b⟩).trans
      ((diagrams_coe q hi hj ⊤).le.trans (Set.Iic.coe_top q).le)
  exact ⟨⟨(x,y), le⟩, rfl⟩

/-- The prefix rectangle, with the two actual positions of the base as bounds. -/
def prefixChart (r : Set.Iic q) :
    PrefixChart r (C.Arrow (d r).1.level) (C.Arrow (d r).2.level) where
  a := (d r).1.locate (d ⊤).1
  b := (d r).2.locate (d ⊤).2
  coord s := ((d r).1.locate (d s).1, (d r).2.locate (d s).2)
  bounded {s} rs := by
    have a := (diagrams_le q hi hj r s).mp rs
    have b := (diagrams_le q hi hj r ⊤).mp le_top
    have c := (diagrams_le q hi hj s ⊤).mp le_top
    exact ⟨(Diagram.locate_order a.1 b.1).mp c.1, (Diagram.locate_order a.2 b.2).mp c.2⟩
  order {s z} rs rz := by
    have a := (diagrams_le q hi hj r s).mp rs
    have b := (diagrams_le q hi hj r z).mp rz
    exact (diagrams_le q hi hj s z).trans
      (and_congr (Diagram.locate_order a.1 b.1) (Diagram.locate_order a.2 b.2))
  realize x y hx hy := by
    have b := (diagrams_le q hi hj r ⊤).mp le_top
    have ax := ((d r).1.sub_le_iff _ _).mpr hx
    have ay := ((d r).2.sub_le_iff _ _).mpr hy
    rw [Diagram.sub_locate b.1] at ax
    rw [Diagram.sub_locate b.2] at ay
    obtain ⟨s, hs⟩ := diagrams_of_le q hi hj ax ay
    have e : d r ≤ d s := by
      rw [hs]
      exact ⟨(d r).1.le_sub _, (d r).2.le_sub _⟩
    refine ⟨s, (diagrams_le q hi hj r s).mpr e, Prod.ext ?_ ?_⟩
    · exact (d r).1.sub_injective ((Diagram.sub_locate e.1).trans (congrArg Prod.fst hs))
    · exact (d r).2.sub_injective ((Diagram.sub_locate e.2).trans (congrArg Prod.snd hs))

theorem prefix_targets {r s : Set.Iic q} (rs : r ≤ s) :
    ((prefixChart q hi hj r).coord s).1.dst = (d s).1.level ∧
    ((prefixChart q hi hj r).coord s).2.dst = (d s).2.level := by
  have a := (diagrams_le q hi hj r s).mp rs
  exact ⟨Diagram.locate_level a.1, Diagram.locate_level a.2⟩

/-- A countability bound on directed, bounded families of loops is enough.
The final diagram construction supplies this bound even for families in
which a common loop continuation need not belong to the family. -/
def LoopBound (C : Levels.{u}) : Prop :=
  ∀ ⦃n⦄ (a : C.Arrow n) (U : Set (C.Arrow n)), DirectedOn (· ≤ ·) U →
    (∀ x ∈ U, x ≤ a) → (∀ x ∈ U, x.dst = n) → U.Countable

theorem Thin.loopBound (thin : C.Thin) : C.LoopBound := by
  intro n a U directed bounded loops
  apply thin a U bounded
  intro x hx y hy
  obtain ⟨w, hw, e, f⟩ := directed x hx y hy
  exact ⟨w, e, f, loops w hw⟩

theorem countable_section_of_bound (bound : C.LoopBound)
    {B : Set (Set.Iic q)} (directed : DirectedOn (· ≤ ·) B)
    (r : Set.Iic q) (same : ∀ s ∈ B, r ≤ s →
      (d s).1.level = (d r).1.level ∧ (d s).2.level = (d r).2.level) :
    {s | s ∈ B ∧ r ≤ s}.Countable := by
  let L := prefixChart q hi hj r
  apply L.section_countable
  · apply bound L.a _ (L.left_directed directed) L.left_bound
    rintro _ ⟨s, hs, rs, rfl⟩
    exact (prefix_targets q hi hj rs).1.trans (same s hs rs).1
  · apply bound L.b _ (L.right_directed directed) L.right_bound
    rintro _ ⟨s, hs, rs, rfl⟩
    exact (prefix_targets q hi hj rs).2.trans (same s hs rs).2

theorem coneLayout_covered_of_bound (bound : C.LoopBound)
    {L : Set I} (hl : L ⊆ indices (C.labels q))
    {P : Type w} [PartialOrder P] {act : Motion h t →* (P ≃o P)}
    (A : LocalNames (Set.Iic q) (system act).Name) : (coneLayout q hi hj hl).Covered A := by
  apply Layout.covered_of_levels _ (fun r => (d r).1.level)
  · exact fun r s rs => Diagram.level_anti ((diagrams_le q hi hj r s).mp rs).1
  · rintro B ⟨x⟩ r _ same
    apply countable_section_of_bound q hi hj bound (A.system.canonical_ideal x).2.2 r
    intro s hs rs
    have e := same s hs rs
    refine ⟨e.1, ?_⟩
    exact (d s).2.root_level.symm.trans (e.2.trans (d r).2.root_level)

variable {T : Type v} [LinearOrder T] [WellFoundedLT T]
    {birth : ∀ n, C.Arrow n → T}
    (stages : ∀ n, Stages (birth n) (fun x : C.Arrow n => x.dst = n))

include stages

theorem countable_section {B : Set (Set.Iic q)} (directed : DirectedOn (· ≤ ·) B)
    (r : Set.Iic q) (same : ∀ s ∈ B, r ≤ s →
      (d s).1.level = (d r).1.level ∧ (d s).2.level = (d r).2.level) :
    {s | s ∈ B ∧ r ≤ s}.Countable := by
  exact countable_section_of_bound q hi hj
    (fun n _ _ => (stages n).countable_loops) directed r same

/-- Every actual fibre is covered by the pool of allowed reference chains. -/
theorem coneLayout_covered {L : Set I} (hl : L ⊆ indices (C.labels q))
    {P : Type w} [PartialOrder P] {act : Motion h t →* (P ≃o P)}
    (A : LocalNames (Set.Iic q) (system act).Name) : (coneLayout q hi hj hl).Covered A := by
  exact coneLayout_covered_of_bound q hi hj
    (fun n _ _ => (stages n).countable_loops) hl A

end
end Halving.Diagrams.Levels
