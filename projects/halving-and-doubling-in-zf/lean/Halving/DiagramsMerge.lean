/- Paper reference: Halving-and-doubling.latex, §2, Lemma 2(2).
Prescribed identifications of positions become equality of labels. -/

import Halving.DiagramsAllocation
import Halving.DiagramsMerger

open scoped Cardinal

/-!
# Realizing finite mergers by actual diagram labels

The prescribed equivalence relation on the positions is equality of labels.
The hypothesis that each overlap is an entire common subdiagram gives exactly
the cone prescribed in the merger plan. After embedding the positions we fill
all unspecified labels in the resulting diagram.
-/

namespace Halving.Diagrams.Levels

universe u

/-- The finite merger conclusion of the category construction. -/
def HasMergers (C : Levels.{u}) : Prop :=
  ∀ {J : Type u} [Finite J] (q : J → ℕ) (P : C.Plan q) (H : ℕ), (∀ i, q i < H) →
    ∃ link : ∀ i, C.Hom H (q i), ∀ i j l (x : C.Hom (q i) l) (y : C.Hom (q j) l),
      C.mul (link i) x = C.mul (link j) y ↔ (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩

/-- A finite index can be numbered before applying the scheduled version. -/
theorem HasFinMergers.hasMergers {C : Levels.{0}} (m : C.HasFinMergers) : C.HasMergers := by
  intro J inst q P H high
  let := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  let Q : C.Plan (q ∘ e) := {
    eqv := fun l => Setoid.comap (fun x => ⟨e x.1, x.2⟩) (P.eqv l)
    overlap := fun i j _ x y h => P.overlap (i := e i) (j := e j) x y h
  }
  obtain ⟨link, spec⟩ := m (q ∘ e) Q H fun i => high (e i)
  refine ⟨Equiv.piCongrLeft (fun i => C.Hom H (q i)) e link, ?_⟩
  intro i j l
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  exact spec i j l

variable {I J : Type u} {h : I → ℕ} {C : Levels.{u}}

namespace Diagram

variable {r s : C.Diagram h}

/-- A shared subdiagram provides an actual arrow with that destination level. -/
theorem embedding (e : r ≤ s) :
    ∃ a : C.Hom r.level s.level, ∀ l (x : C.Hom s.level l),
      r.lab ⟨l, C.mul a x⟩ = s.lab ⟨l, x⟩ := by
  obtain ⟨a, rfl⟩ := e
  exact ⟨a.val, fun _ _ => rfl⟩

theorem lab_eq {l : ℕ} {x y : C.Hom r.level l} :
    r.lab ⟨l,x⟩ = r.lab ⟨l,y⟩ ↔ x = y :=
  ⟨fun e => eq_of_heq (Arrow.mk.inj (r.inj e)).2, fun e => by rw [e]⟩

theorem label_at {i : I} (hi : i ∈ r.labels) {l : ℕ} (grade : h i = l) :
    ∃ a : C.Hom r.level l, r.lab ⟨l,a⟩ = i := by
  obtain ⟨⟨n, a⟩, rfl⟩ := hi
  have e : n = l := (r.grade ⟨n,a⟩).symm.trans grade
  subst e
  exact ⟨a, rfl⟩

/-- A position on the shared subdiagram gives every common label and no others. -/
theorem overlap {w : C.Diagram h} (a : r ≤ w) (b : s ≤ w)
    (all : r.labels ∩ s.labels ⊆ w.labels) :
    ∃ k, ∃ x : C.Hom r.level k, ∃ y : C.Hom s.level k,
      ∀ ⦃l⦄ (u : C.Hom r.level l) (v : C.Hom s.level l),
        r.lab ⟨l,u⟩ = s.lab ⟨l,v⟩ ↔ ∃ z, C.mul x z = u ∧ C.mul y z = v := by
  obtain ⟨x, hx⟩ := embedding a
  obtain ⟨y, hy⟩ := embedding b
  refine ⟨w.level, x, y, ?_⟩
  intro l u v
  constructor
  · intro e
    have hi : r.lab ⟨l,u⟩ ∈ w.labels := all ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩
    obtain ⟨z, hz⟩ := label_at hi (r.grade ⟨l,u⟩)
    exact ⟨z, lab_eq.mp ((hx _ z).trans hz), lab_eq.mp ((hy _ z).trans (hz.trans e))⟩
  · rintro ⟨z, rfl, rfl⟩
    exact (hx _ z).trans (hy _ z).symm

variable (d : J → C.Diagram h)

/-- Pairwise overlaps in a family, including the trivial diagonal ones. -/
def Overlaps : Prop :=
  ∀ i j, ((d i).labels ∩ (d j).labels).Nonempty →
    ∃ w, d i ≤ w ∧ d j ≤ w ∧ (d i).labels ∩ (d j).labels ⊆ w.labels

/-- Each equivalence class is a single actual label, with its correct level. -/
def plan (h : Overlaps d) : C.Plan (fun i => (d i).level) where
  eqv l := Setoid.ker fun x => (d x.1).lab ⟨l,x.2⟩
  overlap i j l u v e := by
    have eq : (d i).lab ⟨l,u⟩ = (d j).lab ⟨l,v⟩ := e
    obtain ⟨w, a, b, all⟩ := h i j ⟨_, ⟨_, rfl⟩, ⟨_, eq.symm⟩⟩
    exact overlap a b all

/-- Merge a finite family at any specified higher level. -/
theorem merge_at [Finite J] (sm : C.SmallArrows 𝔠) (pool : Supplies h)
    (m : C.HasMergers) (e : Overlaps d) (H : ℕ) (high : ∀ i, (d i).level < H) :
    ∃ r : C.Diagram h, r.level = H ∧ ∀ i, r ≤ d i := by
  obtain ⟨link, spec⟩ := m _ (plan d e) H high
  let P := Σ i, C.Arrow (d i).level
  let pos (i : P) := C.front (link i.1) i.2
  let lab (i : P) := (d i.1).lab i.2
  have agree : ∀ i j, pos i = pos j ↔ lab i = lab j := by
    rintro ⟨i, k, x⟩ ⟨j, l, y⟩
    constructor
    · intro he
      have a : k = l := (Arrow.mk.inj he).1
      subst l
      exact (spec i j k x y).mp (eq_of_heq (Arrow.mk.inj he).2)
    · intro he
      have a : k = l := ((d i).grade ⟨k,x⟩).symm.trans
        ((congrArg h he).trans ((d j).grade ⟨l,y⟩))
      subst l
      exact congrArg (Arrow.mk k) ((spec i j k x y).mpr he)
  obtain ⟨f, inj, grade, keep, _⟩ :=
    fill sm pool pos lab agree (fun i => (d i.1).grade _) (Z := ∅) (by simp) (by simp)
  refine ⟨⟨H, f, inj, grade⟩, rfl, fun i => ⟨⟨(d i).level, link i⟩, ?_⟩⟩
  have eq : (fun x => f (C.front (link i) x)) = (d i).lab := funext fun x => keep ⟨i, x⟩
  simp only [sub, eq]

end Diagram

namespace Condition

/-- The common labels are exactly those of a common weakening. This also
covers two disjoint diagrams by taking the empty weakening. -/
def Fits (r s : C.Condition h) : Prop :=
  ∃ w, r ≤ w ∧ s ≤ w ∧ labels r ∩ labels s ⊆ labels w

theorem Fits.symm {r s : C.Condition h} (e : Fits r s) : Fits s r := by
  obtain ⟨w, a, b, f⟩ := e
  exact ⟨w, b, a, fun _ hi => f ⟨hi.2, hi.1⟩⟩

theorem fits_refl (r : C.Condition h) : Fits r r :=
  ⟨r, le_rfl, le_rfl, Set.inter_subset_left⟩

theorem fits_disjoint {r s : C.Condition h} (e : Disjoint (labels r) (labels s)) :
    Fits r s := ⟨⊤, le_top, le_top, fun _ hi => (Set.disjoint_left.mp e hi.1 hi.2).elim⟩

def height : C.Condition h → ℕ := WithTop.recTopCoe 0 Diagram.level

theorem merge_at (d : J → C.Condition h) [Finite J] (sm : C.SmallArrows 𝔠)
    (pool : Supplies h) (m : C.HasMergers) (fits : ∀ i j, Fits (d i) (d j))
    (H : ℕ) (high : ∀ i, height (d i) < H) :
    ∃ r : C.Diagram h, r.level = H ∧ ∀ i, (r : C.Condition h) ≤ d i := by
  let K := {i // d i ≠ ⊤}
  let f (i : K) := (d i.val).untop i.property
  have fe (i : K) : (f i : C.Condition h) = d i.val := WithTop.coe_untop _ _
  have overlap : Diagram.Overlaps f := by
    intro i j p
    obtain ⟨w, a, b, e⟩ := fits i.val j.val
    rw [← fe i] at a e
    rw [← fe j] at b e
    induction w using WithTop.recTopCoe with
    | top => exact (Set.not_nonempty_empty (p.mono e)).elim
    | coe w => exact ⟨w, WithTop.coe_le_coe.mp a, WithTop.coe_le_coe.mp b, e⟩
  have above (i : K) : (f i).level < H := by
    have a := high i.val
    rw [← fe i] at a
    exact a
  obtain ⟨r, hr, all⟩ := Diagram.merge_at f sm pool m overlap H above
  refine ⟨r, hr, fun i => ?_⟩
  by_cases hi : d i = ⊤
  · rw [hi]
    exact le_top
  · rw [← fe ⟨i, hi⟩]
    exact WithTop.coe_le_coe.mpr (all _)

end Condition
end Halving.Diagrams.Levels
