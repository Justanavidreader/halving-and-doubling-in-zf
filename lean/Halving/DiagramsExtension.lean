/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Conservative embeddings preserve products and old cone overlaps. -/

import Halving.DiagramsThin

/-!
# Conservative extensions of the category of diagram positions

An embedding preserves products and has no new right factors between old
arrows. An overlap of old cones is always witnessed below the intersection
point by an old overlap. Both properties are stable under composition.
-/

namespace Halving.Diagrams.Levels

universe u

variable {A B C D : Levels.{u}} {h i j k H : ℕ}

def mapPos (f : ∀ {i j}, A.Hom i j → B.Hom i j) (x : A.Arrow h) : B.Arrow h :=
  ⟨x.dst, f x.val⟩

structure Extension (A B : Levels.{u}) where
  map : ∀ {i j}, A.Hom i j → B.Hom i j
  inj : ∀ {i j}, Function.Injective (map (i := i) (j := j))
  one : ∀ i, map (A.one i) = B.one i
  mul : ∀ {h i j} (x : A.Hom h i) (y : A.Hom i j), map (A.mul x y) = B.mul (map x) (map y)
  factor : ∀ {h i j} (x : A.Hom h i) (y : A.Hom h j) (z : B.Hom i j),
    B.mul (map x) z = map y → ∃ v, map v = z ∧ A.mul x v = y
  overlap : ∀ {i} (x y : A.Arrow i) (w : B.Arrow i),
    mapPos map x ≤ w → mapPos map y ≤ w →
    ∃ z : A.Arrow i, x ≤ z ∧ y ≤ z ∧ mapPos map z ≤ w

namespace Extension

variable (F : Extension A B)

def pos (x : A.Arrow h) := mapPos F.map x

theorem pos_le {x y : A.Arrow h} : F.pos x ≤ F.pos y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨v, _, hv⟩ := F.factor _ _ z hz
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨F.map v, (F.mul _ _).symm.trans (congrArg F.map hv)⟩

theorem pos_injective : Function.Injective (F.pos (h := h)) :=
  fun _ _ he => le_antisymm (F.pos_le.mp he.le) (F.pos_le.mp he.ge)

theorem pos_joins {x y z : A.Arrow h} (hz : Joins x y z) :
    Joins (F.pos x) (F.pos y) (F.pos z) := by
  refine ⟨F.pos_le.mpr hz.left, F.pos_le.mpr hz.right, ?_⟩
  intro w hx hy
  obtain ⟨u, hu, hv, hw⟩ := F.overlap x y w hx hy
  exact (F.pos_le.mpr (hz.least hu hv)).trans hw

def refl (A : Levels.{u}) : Extension A A where
  map x := x
  inj := fun h => h
  one _ := rfl
  mul _ _ := rfl
  factor _ _ v h := ⟨v, rfl, h⟩
  overlap _ _ w hx hy := ⟨w, hx, hy, le_rfl⟩

def comp (G : Extension B C) : Extension A C where
  map x := G.map (F.map x)
  inj := fun h => F.inj (G.inj h)
  one i := by rw [F.one, G.one]
  mul x y := by rw [F.mul, G.mul]
  factor x y u h := by
    obtain ⟨v, hv, he⟩ := G.factor _ _ _ h
    obtain ⟨z, hz, hz'⟩ := F.factor _ _ _ he
    exact ⟨z, (congrArg G.map hz).trans hv, hz'⟩
  overlap x y w hx hy := by
    obtain ⟨v, hv, hv', hw⟩ := G.overlap (F.pos x) (F.pos y) w hx hy
    obtain ⟨z, hz, hz', hvz⟩ := F.overlap x y v hv hv'
    exact ⟨z, hz, hz', (G.pos_le.mpr hvz).trans hw⟩

@[ext] theorem ext {F G : Extension A B}
    (he : ∀ {i j} (x : A.Hom i j), F.map x = G.map x) : F = G := by
  cases F
  cases G
  congr
  exact funext fun _ => funext fun _ => funext fun _ => he _

end Extension

noncomputable def Path.extension {a : C.Hom H (k+1)} (P : Path a)
    (e : C.Hom (k+1) k) : Extension C (P.expanded e) where
  map := P.old e
  inj := fun h => P.old_injective e h
  one _ := rfl
  mul _ _ := rfl
  factor _ _ _ h := P.old_factors e h
  overlap _ _ _ h₁ h₂ := P.old_intersection e h₁ h₂

def Plan.extension {J : Type u} {q : J → ℕ} (P : C.Plan q) (high : ∀ i, q i < H) :
    Extension C (P.merged high) where
  map := Form.old
  inj := fun h => Form.old.inj h
  one _ := rfl
  mul _ _ := rfl
  factor x y z h := by
    obtain ⟨v, hv, hv'⟩ := P.old_factors high h
    exact ⟨v, hv.symm, hv'⟩
  overlap x y w hx hy := ⟨P.shadow high w, (P.old_le high x _).mp hx,
    (P.old_le high y _).mp hy, (P.old_le high _ _).mpr le_rfl⟩

end Halving.Diagrams.Levels
