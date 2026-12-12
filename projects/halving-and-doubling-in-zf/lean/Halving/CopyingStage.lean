/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
The two cones form a product before restriction to a fibre. -/

import Halving.CopyingDiagrams

/-!
# The product of the cones below the original diagrams

We first take the product of the cones below p. The restriction to q is
then performed by Stage.Fibre. For the product order the first coordinate
may be the marker side or the index side.
-/

namespace Halving.Copying

universe u v w z

section RestrictLayout

variable {D : Type u} [PartialOrder D] {A : Type w} {r q p : D} {v : A → D} {U : Set D}

open Diagrams

private theorem join_in_cone {a b : D} {p : D} {ha : a ≤ p} {hb : b ≤ p}
    (j : Joins a b p) :
    Joins (⟨a,ha⟩ : Set.Iic p) ⟨b,hb⟩ ⟨p,le_rfl⟩ :=
  ⟨ha,hb,fun {_} u v ↦ j.least u v⟩

theorem Layout.cone (L : Layout r q p U v) :
    Layout (⟨r,L.rq.trans L.qp⟩ : Set.Iic p) ⟨q,L.qp⟩ ⟨p,le_rfl⟩ (Subtype.val ⁻¹' U)
      (fun i ↦ ⟨v i,L.at_root i⟩) := by
  refine ⟨L.rq,L.qp,L.at_copy,L.at_root,?_,?_,?_⟩
  · exact fun i a h ↦ L.allowed i a.val h
  · exact fun i a h k n ↦ join_in_cone (L.forbidden i a.val h k n)
  · exact fun i j n ↦ join_in_cone (L.pair i j n)

end RestrictLayout

open Diagrams Diagrams.Levels Support

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- Compatible positions have a join inside the two cones. -/
theorem cone_joins (joins : C.HasJoins) {p : C.Condition h} {p' : C.Condition t}
    {r x y : Set.Iic p × Set.Iic p'} (a : r ≤ x) (b : r ≤ y) :
    ∃ z, IsLUB ({x,y} : Set (Set.Iic p × Set.Iic p')) z := by
  let pair (s : Set.Iic p × Set.Iic p') : C.Pair h t := (s.1.val,s.2.val)
  obtain ⟨z,j⟩ := pair_lub joins (show pair r ≤ pair x from a) (show pair r ≤ pair y from b)
  have least (w : C.Pair h t) (hx : pair x ≤ w) (hy : pair y ≤ w) : z ≤ w := by
    apply j.2
    intro s hs
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · exact hx
    · exact (Set.mem_singleton_iff.mp hs).symm ▸ hy
  have zp := least (p,p') ⟨x.1.property,x.2.property⟩ ⟨y.1.property,y.2.property⟩
  refine ⟨(⟨z.1,zp.1⟩,⟨z.2,zp.2⟩), ?_, ?_⟩
  · intro s hs
    change pair s ≤ z
    apply j.1
    exact (Set.mem_insert_iff.mp hs).elim (fun e ↦ by simp [e])
      (fun e ↦ by simp [Set.mem_singleton_iff.mp e])
  · intro u hu
    exact least (pair u) (hu (by simp)) (hu (by simp))

namespace Probes

variable {A : Type w} {r : C.Diagram h} (P : Probes r A)

abbrev base : C.Condition h := r.sub P.b

abbrev start : Set.Iic P.base := ⟨r, P.layout.rq.trans P.layout.qp⟩

abbrev marked : Set.Iic P.base := ⟨r.sub P.a, P.layout.qp⟩

abbrev old : Set.Iic P.base := ⟨P.base, show P.base ≤ P.base from le_rfl⟩

abbrev placed (i : A) : Set.Iic P.base := ⟨P.copy i, P.layout.at_root i⟩

/-- The concrete stage for one family of probes. -/
def stage (joins : C.HasJoins) {p' : C.Condition t}
    {X : Set.Iic P.base × Set.Iic p' → Type z} (F : LocalSystem _ X)
    {r' q' : Set.Iic p'} (le : r' ≤ q') (Z : Set (Set.Iic (P.marked,q'))) :
    Stage X A where
  sys := F
  r := P.start
  q := P.marked
  p := P.old
  h := r'
  k := q'
  hk := le
  joins := fun e f _ _ ↦ cone_joins joins e f
  accepted := Subtype.val ⁻¹' ((fun a ↦ (r.sub a : C.Condition h)) '' P.U)
  pos := P.placed
  layout := P.layout.cone
  ideal := Z

end Probes
end Halving.Copying
