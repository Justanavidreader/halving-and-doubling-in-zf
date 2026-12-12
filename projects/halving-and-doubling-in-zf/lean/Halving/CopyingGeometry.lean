/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
The unchanged coordinate and the copied coordinate determine the tested fibre. -/

import Halving.Ideals
import Halving.Diagrams

/-!
# What a successful placement represents

The copied side is the first coordinate. The two positions h, k of the
second coordinate refer to its current diagram and its marked subdiagram.
We use the full poset up to p for intersections, since the placed copy
need not extend q. Only the test for equality of exact fibres is restricted
to the cone below q.
-/

namespace Halving.Copying

open Diagrams

universe u v w z

variable {D : Type u} [PartialOrder D] {E : Type v} [PartialOrder E]
  {A : Type w}

/-- The placement properties in the first coordinate needed for copying.
Here r ≤ q ≤ p, and U lists the accepted prefixes through q. -/
structure Layout (r q p : D) (U : Set D) (v : A → D) : Prop where
  rq : r ≤ q
  qp : q ≤ p
  at_copy : ∀ i, r ≤ v i
  at_root : ∀ i, v i ≤ p
  allowed : ∀ i a, a ∈ U → a ≤ v i
  forbidden : ∀ i a, r ≤ a → a ≤ q → a ∉ U → Joins a (v i) p
  pair : ∀ i j, i ≠ j → Joins (v i) (v j) p

/-- The profile produced by the diagram construction gives precisely a
layout. In a prefix order r is the identity. -/
theorem layout_of_profiles {v : A → D} {r q p : D} {U : Set D}
    (hrq : r ≤ q) (hqp : q ≤ p) (hr : r ∈ U) (hp : ∀ i, v i ≤ p)
    (profile : ∀ i, {a | a ≤ v i} ∩ {a | a ≤ q} = U)
    (outside : ∀ i a, a ≤ q → a ∉ U → Joins a (v i) p)
    (pair : ∀ i j, i ≠ j → Joins (v i) (v j) p) : Layout r q p U v := by
  have good : ∀ i a, a ∈ U → a ≤ v i := by
    intro i a ha
    rw [← profile i] at ha
    exact ha.1
  exact ⟨hrq, hqp, fun i ↦ good i r hr, hp, good,
    fun i a _ ↦ outside i a, pair⟩

private theorem lub_prod {a b c : D} (h : Joins a b c) (e : E) :
    IsLUB ({(a,e),(b,e)} : Set (D × E)) (c,e) := by
  constructor
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨h.left, le_rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨h.right, le_rfl⟩
  · intro x hx
    have ha : (a,e) ≤ x := hx (by simp)
    have hb : (b,e) ≤ x := hx (by simp)
    exact ⟨h.least ha.1 hb.1, ha.2⟩

variable {X : D × E → Type z} (F : LocalSystem (D × E) X)

/-- The two coordinate tests characterize membership, by directedness
towards weaker representatives and downward closure. -/
theorem factors {r : D} {h : E} (x : X (r,h)) (a : D) (b : E) :
    (a,b) ∈ F.ideal (r,h) x ↔
      (a,h) ∈ F.ideal (r,h) x ∧ (r,b) ∈ F.ideal (r,h) x := by
  constructor
  · intro hx
    obtain ⟨t, ht, h₁, h₂⟩ := F.ideal_directed x _ hx _ (F.self_mem x)
    exact ⟨F.ideal_lower x (show (a,h) ≤ t from ⟨h₁.1, h₂.2⟩) ht,
           F.ideal_lower x (show (r,b) ≤ t from ⟨h₂.1, h₁.2⟩) ht⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, ht, ha, hb⟩ := F.ideal_directed x _ h₁ _ h₂
    exact F.ideal_lower x (show (a,b) ≤ t from ⟨ha.1, hb.2⟩) ht

/-- Passing to a copy in one coordinate leaves the *test* in the
other coordinate unchanged. It must still have the prescribed answer
on the copy itself. -/
theorem test_second {r s : D} {h : E} (hrs : r ≤ s) (y : X (s,h)) (b : E) :
    (r,b) ∈ F.ideal (r,h) (F.incl (Prod.mk_le_mk.mpr ⟨hrs, le_rfl⟩) y) ↔
    (s,b) ∈ F.ideal (s,h) y := by
  rw [F.ideal_incl, factors F y r b]
  exact and_iff_right (F.ideal_lower y
    (show (r,h) ≤ (s,h) from ⟨hrs, le_rfl⟩) (F.self_mem y))

variable {F} {v : A → D} {r q p : D} {h k : E} {U : Set D}

namespace Layout

variable (L : Layout r q p U v)

def incl (F : LocalSystem (D × E) X) (i : A) (y : X (v i,h)) : X (r,h) :=
  F.incl (show (r,h) ≤ (v i,h) from ⟨L.at_copy i, le_rfl⟩) y

/-- A representation on a forbidden prefix intersects the copy at the
root, contradicting the nonrepresentation test there. -/
theorem test_first {i : A} (y : X (v i,h))
    (hn : (p,h) ∉ F.ideal (v i,h) y) {a : D} (hra : r ≤ a) (ha : a ≤ q) :
    (a,h) ∈ F.ideal (r,h) (L.incl F i y) ↔ a ∈ U := by
  unfold incl
  rw [F.ideal_incl]
  constructor
  · intro hx
    by_contra hu
    obtain ⟨t, ht, ha', hv⟩ := F.ideal_directed y _ hx _ (F.self_mem y)
    have hpt : (p,h) ≤ t := ⟨(L.forbidden i a hra ha hu).least ha'.1 hv.1, ha'.2⟩
    exact hn (F.ideal_lower y hpt ht)
  · intro hu
    exact F.ideal_lower y (show (a,h) ≤ (v i,h) from ⟨L.allowed i a hu, le_rfl⟩)
      (F.self_mem y)

/-- The tests asked of a translated representative at its placed diagram.
They do not assume that the copy already belongs to the required fibre. -/
structure Trigger (F : LocalSystem (D × E) X) (k : E) (x : X (r,h))
    (i : A) (y : X (v i,h)) : Prop where
  missing : (p,h) ∉ F.ideal (v i,h) y
  unchanged : ∀ b, h ≤ b → b ≤ k →
    ((v i,b) ∈ F.ideal (v i,h) y ↔ (r,b) ∈ F.ideal (r,h) x)

/-- Both coordinate tests agree with the source on the relevant rectangle. -/
theorem same_tests {i : A} {x : X (r,h)} {y : X (v i,h)}
    (first : ∀ a, r ≤ a → a ≤ q → ((a,h) ∈ F.ideal (r,h) x ↔ a ∈ U))
    (hy : Trigger (p := p) (v := v) F k x i y)
    {d : D × E} (hrd : (r,h) ≤ d) (hdq : d ≤ (q,k)) :
    d ∈ F.ideal (r,h) (L.incl F i y) ↔ d ∈ F.ideal (r,h) x := by
  obtain ⟨a,b⟩ := d
  rw [factors F _ a b, factors F x a b, L.test_first y hy.missing hrd.1 hdq.1,
    first a hrd.1 hdq.1, ← hy.unchanged b hrd.2 hdq.2]
  exact and_congr_right fun _ ↦ test_second F (L.at_copy i) y b

/-- Intersection in the ambient diagram recovers the forbidden root. -/
theorem disjoint_at_copy {i j : A} (hne : i ≠ j) {y : X (v j,h)}
    (hn : (p,h) ∉ F.ideal (v j,h) y)
    (z : X (v i,h)) : L.incl F i z ≠ L.incl F j y := by
  intro he
  let hi : (r,h) ≤ (v i,h) := ⟨L.at_copy i, le_rfl⟩
  let hj : (r,h) ≤ (v j,h) := ⟨L.at_copy j, le_rfl⟩
  let hp : (r,h) ≤ (p,h) := ⟨L.rq.trans L.qp, le_rfl⟩
  have hm : L.incl F j y ∈ Set.range (F.incl hi) ∩ Set.range (F.incl hj) :=
    ⟨⟨z, he⟩, y, rfl⟩
  rw [F.range_inter hi hj hp (lub_prod (L.pair i j hne) h)] at hm
  apply hn
  rw [← F.ideal_incl hj]
  exact (F.descends_iff _ hp).mp hm

/-- Equality of tests inside the cone determines the *whole* ideal
computed in that cone, including positions incomparable with the original
diagram. No assertion that the full ideals below p agree is needed. -/
theorem same_ideal
    (join : ∀ {r s t : D × E}, r ≤ s → r ≤ t → s ≤ (q,k) → t ≤ (q,k) →
      ∃ u, IsLUB ({s,t} : Set (D × E)) u)
    (hh : h ≤ k) {i : A} {x : X (r,h)} {y : X (v i,h)}
    (first : ∀ a, r ≤ a → a ≤ q → ((a,h) ∈ F.ideal (r,h) x ↔ a ∈ U))
    (hy : Trigger (p := p) (v := v) F k x i y) :
    (F.restrictCompatible (q,k) join).ideal ⟨(r,h), L.rq, hh⟩ (L.incl F i y) =
      (F.restrictCompatible (q,k) join).ideal ⟨(r,h), L.rq, hh⟩ x := by
  have test (d : Set.Iic (q,k)) (a : (⟨(r,h), L.rq, hh⟩ : Set.Iic (q,k)) ≤ d) :
      (F.restrictCompatible (q,k) join).Descends (L.incl F i y) a ↔
      (F.restrictCompatible (q,k) join).Descends x a := by
    rw [F.restrictCompatible_descends_iff, F.restrictCompatible_descends_iff,
      F.descends_iff, F.descends_iff]
    exact L.same_tests first hy (d := d.val) a d.property
  ext t
  constructor
  · rintro ⟨d, a, b, hd⟩
    exact ⟨d, a, b, (test d a).mp hd⟩
  · rintro ⟨d, a, b, hd⟩
    exact ⟨d, a, b, (test d a).mpr hd⟩

end Layout
end Halving.Copying
