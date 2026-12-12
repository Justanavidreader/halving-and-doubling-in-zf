/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
The two coordinate orders present the same local name system. -/

import Halving.OrbitsNameAction

/-!
# The two orderings of the index and marker charts

The common local name system is indexed by the cone of the pair of old
diagrams. Copying uses a product of two cones, writing the moved
coordinate first. Reindexing the system preserves the underlying names.
-/

namespace Halving

universe d e n u

variable {D : Type d} {E : Type e} [PartialOrder D] [PartialOrder E]

/-- The two coordinate cones in the original order. -/
def chartIso (p : D) (q : E) : (Set.Iic p × Set.Iic q) ≃o Set.Iic (p,q) where
  toFun z := ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
  invFun z := (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The same two cones with the marker coordinate first. -/
def chartIsoSwap (p : D) (q : E) : (Set.Iic q × Set.Iic p) ≃o Set.Iic (p,q) where
  toFun z := ⟨(z.2.val, z.1.val), z.2.property, z.1.property⟩
  invFun z := (⟨z.val.2, z.property.2⟩, ⟨z.val.1, z.property.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

namespace LocalNames

variable {N : Type n} (A : LocalNames D N) (f : E ≃o D)

/-- Reindex the two tables with no change to their domain of names. -/
def reindex : LocalNames E N where
  adm t := A.adm (f t)
  eq t := A.eq (f t)
  equiv _ := A.equiv _
  mono a := A.mono (f.monotone a)
  decide a := A.decide (f.monotone a)
  inter {r s t x y} a b hx hy he := by
    obtain ⟨u, hs, ht, z, hz, zx, zy⟩ := A.inter (f.monotone a) (f.monotone b) hx hy he
    obtain ⟨v, rfl⟩ := f.surjective u
    exact ⟨v, f.le_iff_le.mp hs, f.le_iff_le.mp ht, z, hz, zx, zy⟩

def reindexTransport : (A.reindex f).Transport A where
  diag := f
  name := Equiv.refl _
  adm_iff _ _ := Iff.rfl
  eq_iff _ _ _ := Iff.rfl

theorem reindex_incl {r s : E} (a : r ≤ s) (x : A.Rep (f s)) :
    (A.reindex f).system.incl a x = A.system.incl (f.monotone a) x := rfl

theorem reindex_ideal {r : E} (x : A.Rep (f r)) :
    (A.reindex f).system.ideal r x = f ⁻¹' A.system.ideal (f r) x := by
  ext t
  constructor
  · rintro ⟨w, a, b, y, hy⟩
    exact ⟨f w, f.monotone a, f.monotone b, y, hy⟩
  · rintro ⟨u, a, b, y, hy⟩
    obtain ⟨w, rfl⟩ := f.surjective u
    exact ⟨w, f.le_iff_le.mp a, f.le_iff_le.mp b, y, hy⟩

variable {U : Type u} [AddCommGroup U] [AddAction U N] {K : AddSubgroup U}
    {low : D → Prop}

theorem Invisible.reindex {A : LocalNames D N} (V : A.Invisible K low) (f : E ≃o D) :
    (A.reindex f).Invisible K (fun r => low (f r)) where
  weaker a := V.weaker (f.monotone a)
  adm hs := V.adm hs
  eq hs := V.eq hs

end LocalNames

namespace Copying.Stage

universe y z c

variable {Z : D × E → Type z} {A : Type c} {T : Type y} [PartialOrder T] {N : Type n}

/-- A chart presenting a copying stage by a local name system. -/
structure Chart (S : Stage Z A) (B : LocalNames T N) where
  pos : D × E ≃o T
  cls : ∀ j, Z j ≃ B.Rep (pos j)
  weakening : ∀ {j k} (a : j ≤ k) (z : Z k),
    cls j (S.sys.incl a z) = B.system.incl (pos.monotone a) (cls k z)

/-- The canonical chart when the system is defined by reindexing, as for
the two products of cones above. -/
def Chart.reindexed (B : LocalNames T N) (f : D × E ≃o T)
    (S : Stage (B.reindex f).Rep A) (he : S.sys = (B.reindex f).system) :
    Chart S B where
  pos := f
  cls _ := Equiv.refl _
  weakening _ _ := by rw [he]; rfl

namespace Chart

variable {S : Stage Z A} {B : LocalNames T N} (C : Chart S B)

theorem test {j k : D × E} (a : j ≤ k) (z : Z j) :
    k ∈ S.sys.ideal j z ↔ C.pos k ∈ B.system.ideal (C.pos j) (C.cls j z) := by
  rw [← S.sys.descends_iff z a, ← B.system.descends_iff _ (C.pos.monotone a)]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (C.weakening a w).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := (C.cls k).surjective w
    exact ⟨v, (C.cls j).injective ((C.weakening a v).trans hw)⟩

variable {U : Type u} [AddCommGroup U] [AddAction U N] {K : AddSubgroup U}
    {low : T → Prop} (V : B.Invisible K low) {j : D × E} (hj : low (C.pos j))
    (H : AddSubgroup U) (sub : H ≤ K)

/-- The quotient action in the coordinates of a chart. -/
@[instance_reducible] noncomputable def action : AddAction H (Z j) :=
  let _ := V.repAction hj H sub
  Equiv.addAction H (C.cls j)

theorem cls_move (g : H) (w : Z j) :
    let _ := C.action V hj H sub
    C.cls j (g +ᵥ w) = V.spinRep hj g.val (sub g.property) (C.cls j w) :=
  (C.cls j).apply_symm_apply _

theorem tests_move (g : H) (w : Z j) {k : D × E} (a : j ≤ k) :
    let _ := C.action V hj H sub
    k ∈ S.sys.ideal j (g +ᵥ w) ↔ k ∈ S.sys.ideal j w := by
  dsimp only
  rw [C.test a, C.test a, C.cls_move V hj H sub, V.spinRep_ideal]

end Chart
end Copying.Stage

namespace CopySide

attribute [local instance] ordD ordE actionK

universe k x y

variable {K : Type k} {X : Type x} [AddCommGroup K] [AddAction K X]
    {N : Type n} {T : Type y} [PartialOrder T] {B : LocalNames T N}
    {U : Type u} [AddCommGroup U] [AddAction U N]
    (s : CopySide K X) (C : s.stage.Chart B)
    {L : AddSubgroup U} {low : T → Prop} (V : B.Invisible L low)
    (hp : low (C.pos (s.stage.p, s.stage.h)))
    (H : AddSubgroup U) (sub : H ≤ L)

/-- Preservation of the old-marker tests required by `ReplacementData.ofLocal`
now follows from invisibility on local names alone. -/
theorem preserves_of_chart :
    let _ := C.action V hp H sub
    s.Preserves H := by
  dsimp only
  intro g w b hb _
  exact C.tests_move V hp H sub g w (show (s.stage.p, s.stage.h) ≤ (s.stage.p, b)
    from ⟨le_rfl, hb⟩)

end CopySide

namespace ReplacementData

open Support

attribute [local instance] CopySide.ordD CopySide.ordE CopySide.actionK

universe x y

variable {I : Type u} {h : I → ℕ} {J : Set I} {m n : ℕ} {X : Type x}
    [AddAction (rotationGroup h J m) X] {N : Type*} [AddAction (Rotation h) N]
    {T : Type y} [PartialOrder T] {B : LocalNames T N}
    (s : CopySide (rotationGroup h J m) X) (C : s.stage.Chart B)
    {K L : AddSubgroup (Rotation h)} {low small : T → Prop}
    (V : B.Invisible K low) (W : B.Invisible L small)
    (hs : low (C.pos (s.stage.r, s.stage.h)))
    (hp : small (C.pos (s.stage.p, s.stage.h)))
    (sub : rotationGroup h J m ≤ K) (sub' : rotationGroup h J n ≤ L)

/-- The compatibility needed by `ofLocal` follows from reading the original
action on one current representative and using the *same* rotation at the
old-marker chart. -/
theorem compatible_of_chart
    (read : ∀ (g : rotationGroup h J m) (x : X),
      C.cls _ (s.present (g +ᵥ x)).val =
        V.spinRep hs g.val (sub g.property) (C.cls _ (s.present x).val)) :
    let _ := C.action W hp (rotationGroup h J n) sub'
    ∀ (g : rotationGroup h J m) (a : rotationGroup h J n), g.val = a.val →
      ∀ (w : s.Z (s.stage.p, s.stage.h)) x, s.stage.includeOld w = (s.present x).val →
        s.stage.includeOld (a +ᵥ w) = (s.present (g +ᵥ x)).val := by
  dsimp only
  intro g a he w x hw
  apply (C.cls (s.stage.r, s.stage.h)).injective
  rw [read, ← hw]
  unfold Copying.Stage.includeOld
  rw [C.weakening, C.weakening, C.cls_move W hp _ sub']
  exact V.spinRep_incl hs W hp _ g.val a.val _ _ he _

end ReplacementData
end Halving
