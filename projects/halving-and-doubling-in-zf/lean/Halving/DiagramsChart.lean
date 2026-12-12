/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Stage-and-index slots identify arrows across a chain of categories. -/

import Halving.DiagramsCodes
import Halving.DiagramsExtension
import Mathlib.Order.WithBot

/-!
# Stages labelled by slots

Every arrow has a slot consisting of its first stage and an index at that
stage. Initial arrows receive bottom stage. Preserving slots makes maps
between given stages unique, even though the underlying categories and
their arrow types vary.
-/

namespace Halving.Diagrams.Levels

variable {I : Type} [LinearOrder I] {i j h k : ℕ}

structure Chart (I : Type) [LinearOrder I] where
  C : Levels.{0}
  slot : ∀ {i j}, C.Hom i j → Slot I
  inj : ∀ {i j}, Function.Injective (slot (i := i) (j := j))
  joins : C.HasJoins
  drops : ∀ k, Nonempty (C.Hom (k+1) k)

namespace Chart

variable {A B D : Chart I}

def age (A : Chart I) (x : A.C.Hom i j) : WithBot I := (A.slot x).1

def birth (A : Chart I) (x : A.C.Arrow i) : WithBot I := A.age x.val

/-- A conservative inclusion containing all the old stage strata. -/
structure Inclusion (A B : Chart I) extends Extension A.C B.C where
  slots : ∀ {i j} (x : A.C.Hom i j), B.slot (map x) = A.slot x
  covers : ∀ {i j h k} (x : A.C.Hom i j) (y : B.C.Hom h k),
    B.age y ≤ A.age x → ∃ z, map z = y

namespace Inclusion

theorem age_eq (f : A.Inclusion B) (x : A.C.Hom i j) :
    B.age (f.map x) = A.age x := congrArg Prod.fst (f.slots x)

def refl (A : Chart I) : A.Inclusion A where
  toExtension := Extension.refl A.C
  slots _ := rfl
  covers _ y _ := ⟨y, rfl⟩

def comp (f : A.Inclusion B) (g : B.Inclusion D) : A.Inclusion D where
  toExtension := f.toExtension.comp g.toExtension
  slots x := (g.slots _).trans (f.slots x)
  covers x y h := by
    obtain ⟨u, rfl⟩ := g.covers (f.map x) y (h.trans_eq (f.age_eq x).symm)
    obtain ⟨v, rfl⟩ := f.covers x u ((g.age_eq u).symm.trans_le h)
    exact ⟨v, rfl⟩

end Inclusion

instance : Preorder (Chart I) where
  le A B := Nonempty (A.Inclusion B)
  le_refl A := ⟨Inclusion.refl A⟩
  le_trans _ _ _ h h' := ⟨Inclusion.comp (Classical.choice h) (Classical.choice h')⟩

noncomputable def inclusion (hab : A ≤ B) : A.Inclusion B := Classical.choice hab

noncomputable def emb (hab : A ≤ B) : Extension A.C B.C := (inclusion hab).toExtension

theorem slot_emb (hab : A ≤ B) (x : A.C.Hom i j) :
    B.slot ((emb hab).map x) = A.slot x := (inclusion hab).slots x

theorem age_emb (hab : A ≤ B) (x : A.C.Hom i j) :
    B.age ((emb hab).map x) = A.age x := (inclusion hab).age_eq x

theorem birth_emb (hab : A ≤ B) (x : A.C.Arrow i) :
    B.birth ((emb hab).pos x) = A.birth x := age_emb hab x.val

theorem cover (hab : A ≤ B) (x : A.C.Hom i j) (y : B.C.Hom h k)
    (h : B.age y ≤ A.age x) : ∃ z, (emb hab).map z = y := (inclusion hab).covers x y h

theorem cover_pos (hab : A ≤ B) (x : A.C.Arrow i) (y : B.C.Arrow h)
    (h : B.birth y ≤ A.birth x) : ∃ z, (emb hab).pos z = y := by
  obtain ⟨z, hz⟩ := cover hab x.val y.val h
  exact ⟨Arrow.mk y.dst z, congrArg (Arrow.mk y.dst) hz⟩

theorem emb_eq (hab : A ≤ B) (f : A.Inclusion B) : emb hab = f.toExtension :=
  Extension.ext fun x => B.inj ((slot_emb hab x).trans (f.slots x).symm)

theorem emb_refl (A : Chart I) : emb (le_refl A) = Extension.refl A.C :=
  emb_eq _ (Inclusion.refl A)

theorem emb_trans (hab : A ≤ B) (hbd : B ≤ D) :
    emb (hab.trans hbd) = (emb hab).comp (emb hbd) :=
  emb_eq _ ((inclusion hab).comp (inclusion hbd))

theorem map_trans (hab : A ≤ B) (hbd : B ≤ D) (x : A.C.Hom i j) :
    (emb hbd).map ((emb hab).map x) = (emb (hab.trans hbd)).map x := by
  apply D.inj
  rw [slot_emb, slot_emb, slot_emb]

def Before (i : I) (A : Chart I) : Prop :=
  ∀ ⦃h k⦄ (x : A.C.Hom h k), A.age x < i

def After (i : I) (A : Chart I) : Prop :=
  (∀ ⦃h k⦄ (x : A.C.Hom h k), A.age x ≤ i) ∧
    ∃ h k, ∃ x : A.C.Hom h k, A.age x = i

/-- Stage invariants. The strict target inequality records the level drop
at the old gate. -/
structure Regular (A : Chart I) : Prop where
  thin : A.C.Thin
  joins : ∀ ⦃h⦄ ⦃x y w : A.C.Arrow h⦄, x ≤ w → y ≤ w →
    ∃ z, Joins x y z ∧ A.birth z ≤ max (A.birth x) (A.birth y)
  same_head : ∀ ⦃h⦄ ⦃x z t : A.C.Arrow h⦄, x ≤ z → A.birth z = A.birth x →
    A.birth t < A.birth x → t ≤ z → t ≤ x
  exit : ∀ ⦃h⦄ ⦃x y : A.C.Arrow h⦄, x ≤ y → A.birth y < A.birth x →
    ∃ g m, Gate A.birth x g ∧ g.dst < m.dst ∧ A.birth m < A.birth x ∧ m ≤ g ∧
      ∀ ⦃t⦄, A.birth t < A.birth x → t ≤ x → t ≤ m

end Chart
end Halving.Diagrams.Levels
