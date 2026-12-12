/- Paper reference: Halving-and-doubling.latex, §5.
A two-coordinate prefix chart controls a countable upper section of an ideal. -/

import Halving.Ideals
import Halving.Diagrams

/-!
# Two coordinates and the countable upper section

The data of a prefix chart are local to one position. In particular only
the interval of weakenings of that position must be a product of two
prefix intervals. The coordinates away from the interval are unused.
-/

namespace Halving

universe u v w i j z

/-- A product of prefix intervals parametrizes the weakenings of a condition
inside the fixed cone. -/
structure PrefixChart {D : Type u} [PartialOrder D] (r : D)
    (A : Type v) (B : Type w) [PartialOrder A] [PartialOrder B] where
  a : A
  b : B
  coord : D → A × B
  bounded : ∀ {s}, r ≤ s → coord s ≤ (a,b)
  order : ∀ {s t}, r ≤ s → r ≤ t → (s ≤ t ↔ coord s ≤ coord t)
  realize : ∀ x y, x ≤ a → y ≤ b → ∃ s, r ≤ s ∧ coord s = (x,y)

namespace PrefixChart

variable {D : Type u} [PartialOrder D] {r : D}
  {A : Type v} {B : Type w} [PartialOrder A] [PartialOrder B]
  (C : PrefixChart r A B) {I : Set D}

/-- The accepted positions in the first coordinate. -/
def left (I : Set D) : Set A :=
  {x | ∃ s ∈ I, r ≤ s ∧ (C.coord s).1 = x}

/-- The accepted positions in the second coordinate. -/
def right (I : Set D) : Set B :=
  {y | ∃ s ∈ I, r ≤ s ∧ (C.coord s).2 = y}

theorem left_bound : ∀ x ∈ C.left I, x ≤ C.a := by
  rintro _ ⟨s, _, h, rfl⟩
  exact (C.bounded h).1

theorem right_bound : ∀ y ∈ C.right I, y ≤ C.b := by
  rintro _ ⟨s, _, h, rfl⟩
  exact (C.bounded h).2

theorem left_lower (lower : IsLowerSet I) : IsLowerSet (C.left I) := by
  rintro _ x h ⟨s, hs, a, rfl⟩
  obtain ⟨t, b, e⟩ := C.realize x (C.coord s).2 (h.trans (C.bounded a).1) (C.bounded a).2
  have ht : t ≤ s := (C.order b a).mpr (by rw [e]; exact ⟨h, le_rfl⟩)
  exact ⟨t, lower ht hs, b, congrArg Prod.fst e⟩

theorem right_lower (lower : IsLowerSet I) : IsLowerSet (C.right I) := by
  rintro _ y h ⟨s, hs, a, rfl⟩
  obtain ⟨t, b, e⟩ := C.realize (C.coord s).1 y (C.bounded a).1 (h.trans (C.bounded a).2)
  have ht : t ≤ s := (C.order b a).mpr (by rw [e]; exact ⟨le_rfl, h⟩)
  exact ⟨t, lower ht hs, b, congrArg Prod.snd e⟩

theorem left_directed (directed : DirectedOn (· ≤ ·) I) :
    DirectedOn (· ≤ ·) (C.left I) := by
  rintro _ ⟨s, hs, a, rfl⟩ _ ⟨t, ht, b, rfl⟩
  obtain ⟨u, hu, c, d⟩ := directed s hs t ht
  have e := a.trans c
  exact ⟨_, ⟨u, hu, e, rfl⟩, ((C.order a e).mp c).1, ((C.order b e).mp d).1⟩

theorem right_directed (directed : DirectedOn (· ≤ ·) I) :
    DirectedOn (· ≤ ·) (C.right I) := by
  rintro _ ⟨s, hs, a, rfl⟩ _ ⟨t, ht, b, rfl⟩
  obtain ⟨u, hu, c, d⟩ := directed s hs t ht
  have e := a.trans c
  exact ⟨_, ⟨u, hu, e, rfl⟩, ((C.order a e).mp c).2, ((C.order b e).mp d).2⟩

theorem left_ideal (hr : r ∈ I) (lower : IsLowerSet I) (directed : DirectedOn (· ≤ ·) I) :
    (C.left I).Nonempty ∧ IsLowerSet (C.left I) ∧ DirectedOn (· ≤ ·) (C.left I) :=
  ⟨⟨_, r, hr, le_rfl, rfl⟩, C.left_lower lower, C.left_directed directed⟩

theorem right_ideal (hr : r ∈ I) (lower : IsLowerSet I) (directed : DirectedOn (· ≤ ·) I) :
    (C.right I).Nonempty ∧ IsLowerSet (C.right I) ∧ DirectedOn (· ≤ ·) (C.right I) :=
  ⟨⟨_, r, hr, le_rfl, rfl⟩, C.right_lower lower, C.right_directed directed⟩

/-- Testing the two projections separately is sufficient. -/
theorem mem_iff (lower : IsLowerSet I) (directed : DirectedOn (· ≤ ·) I)
    {s : D} (hs : r ≤ s) :
    s ∈ I ↔ (C.coord s).1 ∈ C.left I ∧ (C.coord s).2 ∈ C.right I := by
  constructor
  · exact fun h => ⟨⟨s, h, hs, rfl⟩, ⟨s, h, hs, rfl⟩⟩
  · rintro ⟨⟨u, hu, a, e⟩, v, hv, b, f⟩
    obtain ⟨w, hw, c, d⟩ := directed u hu v hv
    have k := a.trans c
    apply lower ((C.order hs k).mpr _) hw
    exact ⟨e ▸ ((C.order a k).mp c).1, f ▸ ((C.order b k).mp d).2⟩

theorem rectangle (lower : IsLowerSet I) (directed : DirectedOn (· ≤ ·) I) :
    C.coord '' {s | s ∈ I ∧ r ≤ s} = C.left I ×ˢ C.right I := by
  ext p
  constructor
  · rintro ⟨s, ⟨h, a⟩, rfl⟩
    exact (C.mem_iff lower directed a).mp h
  · rintro ⟨hx, hy⟩
    obtain ⟨s, a, e⟩ := C.realize p.1 p.2 (C.left_bound _ hx) (C.right_bound _ hy)
    have h : s ∈ I := (C.mem_iff lower directed a).mpr (by rw [e]; exact ⟨hx, hy⟩)
    exact ⟨s, ⟨h, a⟩, e⟩

theorem section_countable (h : (C.left I).Countable) (k : (C.right I).Countable) :
    {s | s ∈ I ∧ r ≤ s}.Countable := by
  let U := {s | s ∈ I ∧ r ≤ s}
  let f (s : U) : C.left I ×ˢ C.right I :=
    ⟨C.coord s.val, ⟨s.val, s.property.1, s.property.2, rfl⟩,
      ⟨s.val, s.property.1, s.property.2, rfl⟩⟩
  let := (h.prod k).to_subtype
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := f)
  intro x y e
  have eq : C.coord x.val = C.coord y.val := congrArg Subtype.val e
  exact Subtype.ext (le_antisymm ((C.order x.property.2 y.property.2).mpr eq.le)
    ((C.order y.property.2 x.property.2).mpr eq.ge))

variable {T : Type i} {U : Type j} [LinearOrder T] [WellFoundedLT T]
  [LinearOrder U] [WellFoundedLT U] {birthA : A → T} {birthB : B → U}
  {loopA : A → Prop} {loopB : B → Prop}

/-- The diagram countability theorem applied separately to each projection. -/
theorem countable_loops (leftStages : Diagrams.Stages birthA loopA)
    (rightStages : Diagrams.Stages birthB loopB) (directed : DirectedOn (· ≤ ·) I)
    (loops : ∀ s ∈ I, r ≤ s → loopA (C.coord s).1 ∧ loopB (C.coord s).2) :
    {s | s ∈ I ∧ r ≤ s}.Countable := by
  apply C.section_countable
  · apply leftStages.countable_loops (C.left_directed directed) C.left_bound
    rintro _ ⟨s, hs, a, rfl⟩
    exact (loops s hs a).1
  · apply rightStages.countable_loops (C.right_directed directed) C.right_bound
    rintro _ ⟨s, hs, a, rfl⟩
    exact (loops s hs a).2

end PrefixChart

namespace LocalSystem

variable {D : Type u} [PartialOrder D] {X : D → Type z} (F : LocalSystem D X)
  {I : Set D} {h m : D → ℕ}
  {A : D → Type v} {B : D → Type w}
  [∀ r, PartialOrder (A r)] [∀ r, PartialOrder (B r)]
  {T : Type i} {U : Type j} [LinearOrder T] [WellFoundedLT T]
  [LinearOrder U] [WellFoundedLT U] {birthA : ∀ r, A r → T} {birthB : ∀ r, B r → U}
  {loopA : ∀ r, A r → Prop} {loopB : ∀ r, B r → Prop}

/-- The cofinal chain at an inhabited canonical fibre. Prefix types may depend
on the starting condition. The sole link between levels and loops required is
that an extension preserving both levels gives loops in the two charts. -/
theorem cofinal_chain (p : F.CanonicalFibre I) (hh : Antitone h) (hm : Antitone m)
    (chart : ∀ r : D, PrefixChart r (A r) (B r))
    (leftStages : ∀ r, Diagrams.Stages (birthA r) (loopA r))
    (rightStages : ∀ r, Diagrams.Stages (birthB r) (loopB r))
    (loops : ∀ r s, r ≤ s → h s = h r → m s = m r →
      loopA r ((chart r).coord s).1 ∧ loopB r ((chart r).coord s).2) :
    ∃ c : CofinalChain I, (∀ d ∈ I, h (c.seq 0) + m (c.seq 0) ≤ h d + m d) ∧
      ∀ j, h (c.seq j) = h (c.seq 0) ∧ m (c.seq j) = m (c.seq 0) := by
  obtain ⟨hne, _, directed⟩ := F.canonical_ideal p
  apply CofinalChain.of_levels hne directed hh hm
  intro r _ constant
  apply (chart r).countable_loops (leftStages r) (rightStages r) directed
  intro s hs a
  exact loops r s a (constant s hs a).1 (constant s hs a).2

end LocalSystem

end Halving
