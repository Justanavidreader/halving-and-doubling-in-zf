/- Paper reference: Halving-and-doubling.latex, §2.
Assigning labels within levels extends a small partial prescription. -/

import Halving.DiagramsAction

open scoped Cardinal

/-!
# Filling a labelled diagram

At every level there are more labels than positions in one diagram. A
compatible prescription, even one listing a position more than once,
extends to an injection on all positions. New labels can avoid a given
small set. We use this to place a subdiagram at a specified arrow and to
put a bounded collection of additional labels in a disjoint diagram.
-/

namespace Halving.Diagrams.Levels

open Cardinal

universe u

variable {I : Type u} {h : I → ℕ} {C : Levels.{u}}

/-- Every level, including the bottom one, has enough labels. -/
def Supplies (h : I → ℕ) : Prop := ∀ n, 𝔠 < #{i : I // h i = n}

/-- Strict drops have sufficiently many positions for the covering argument. -/
def ManyArrows (C : Levels.{u}) (bound : Cardinal.{u} := ℵ₁) : Prop :=
  ∀ {H k}, k < H → bound ≤ #(C.Hom H k)

/-- A small set of forbidden labels leaves enough room on each level. -/
theorem fresh (sm : C.SmallArrows 𝔠) (pool : Supplies h) (H : ℕ) {Z : Set I} (hz : #Z ≤ 𝔠) :
    ∃ f : C.Arrow H → I, Function.Injective f ∧ (∀ x, h (f x) = x.dst) ∧ ∀ x, f x ∉ Z := by
  let L (n : ℕ) := {i : I // h i = n}
  let U (n : ℕ) : Set (L n) := {i | i.val ∈ Z}
  have ex (n : ℕ) : Nonempty (C.Arrow H ↪ ((U n)ᶜ : Set (L n))) := by
    have small : #(U n) ≤ 𝔠 := by
      let f (i : U n) : Z := ⟨i.val.val, i.property⟩
      have inj : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : Z => z.val) e))
      exact (mk_le_of_injective inj).trans hz
    let : Infinite (L n) := infinite_iff.mpr (aleph0_le_continuum.trans (pool n).le)
    apply (le_def _ _).mp
    rw [mk_compl_of_infinite (U n) (small.trans_lt (pool n))]
    exact (sm H).trans (pool n).le
  let p (n : ℕ) := Classical.choice (ex n)
  let f (x : C.Arrow H) := (p x.dst x).val.val
  have grade (x : C.Arrow H) : h (f x) = x.dst := (p x.dst x).val.property
  refine ⟨f, ?_, grade, fun x => (p x.dst x).property⟩
  rintro ⟨k, x⟩ ⟨l, y⟩ e
  have eq : k = l := (grade ⟨k, x⟩).symm.trans
    ((congrArg h e).trans (grade ⟨l, y⟩))
  subst l
  exact (p k).injective (Subtype.ext (Subtype.ext e))

/-- A prescription uses at most one value at each specified position and
puts different labels at different positions. The remaining positions get
fresh labels disjoint from both the prescription and the forbidden set. -/
theorem fill (sm : C.SmallArrows 𝔠) (pool : Supplies h) {H : ℕ} {P : Type u}
    (pos : P → C.Arrow H) (lab : P → I)
    (agree : ∀ i j, pos i = pos j ↔ lab i = lab j)
    (grade : ∀ i, h (lab i) = (pos i).dst)
    {Z : Set I} (hz : #Z ≤ 𝔠) (disj : ∀ i, lab i ∉ Z) :
    ∃ f : C.Arrow H → I, Function.Injective f ∧ (∀ x, h (f x) = x.dst) ∧
      (∀ i, f (pos i) = lab i) ∧ ∀ x, f x ∉ Z := by
  classical
  have small : #(Set.range lab) ≤ 𝔠 := by
    let g (i : Set.range lab) := pos i.property.choose
    have inj : Function.Injective g := by
      intro i j e
      exact Subtype.ext (i.property.choose_spec.symm.trans
        (((agree _ _).mp e).trans j.property.choose_spec))
    exact (mk_le_of_injective inj).trans (sm H)
  have hu := (mk_union_le Z (Set.range lab)).trans
    (add_le_of_le aleph0_le_continuum hz small)
  obtain ⟨g, gi, gh, gz⟩ := fresh sm pool H hu
  let f (a : C.Arrow H) := if e : a ∈ Set.range pos then lab e.choose else g a
  have keep (i : P) : f (pos i) = lab i := by
    have e : pos i ∈ Set.range pos := ⟨i, rfl⟩
    exact (dite_eq_left e).trans ((agree _ _).mp e.choose_spec)
  have free {x} (e : x ∉ Set.range pos) : f x = g x := dite_eq_right e
  have apart (x i) : g x ≠ lab i := fun he => gz x (Or.inr ⟨i, he.symm⟩)
  refine ⟨f, ?_, ?_, keep, ?_⟩
  · intro x y e
    by_cases hx : x ∈ Set.range pos
    · obtain ⟨i, rfl⟩ := hx
      rw [keep] at e
      by_cases hy : y ∈ Set.range pos
      · obtain ⟨j, rfl⟩ := hy
        rw [keep] at e
        exact (agree _ _).mpr e
      · exact (apart y i ((free hy).symm.trans e.symm)).elim
    · rw [free hx] at e
      by_cases hy : y ∈ Set.range pos
      · obtain ⟨j, rfl⟩ := hy
        exact (apart x j (e.trans (keep j))).elim
      · exact gi (e.trans (free hy))
  · intro x
    by_cases hx : x ∈ Set.range pos
    · obtain ⟨i, rfl⟩ := hx
      rw [keep, grade]
    · rw [free hx, gh]
  · intro x
    by_cases hx : x ∈ Set.range pos
    · obtain ⟨i, rfl⟩ := hx
      rw [keep]
      exact disj i
    · rw [free hx]
      exact fun e => gz x (Or.inl e)

/-- Fill a disjoint diagram of a prescribed higher level with the requested
labels already at their proper levels. -/
theorem disjoint_cover (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (pool : Supplies h)
    {Z A : Set I} (hz : #Z ≤ 𝔠) (ha : #A ≤ 𝔠) (apart : Disjoint A Z)
    {H : ℕ} (high : ∀ i ∈ A, h i < H) :
    ∃ r : C.Diagram h, r.level = H ∧ A ⊆ r.labels ∧ Disjoint r.labels Z := by
  have ex (n : ℕ) (hn : n < H) : Nonempty (A ↪ C.Hom H n) :=
    (le_def _ _).mp (ha.trans (many hn))
  let p n hn := Classical.choice (ex n hn)
  let pos (i : A) : C.Arrow H := ⟨h i.val, p _ (high _ i.property) i⟩
  have agree (i j : A) : pos i = pos j ↔ i.val = j.val := by
    constructor
    · intro e
      have eq := Arrow.mk.inj e
      have hu : ∀ (n m : ℕ) (a : n < H) (b : m < H),
          n = m → HEq (p n a i) (p m b j) → i = j := by
        rintro _ _ a _ rfl he
        exact (p _ a).injective (eq_of_heq he)
      exact congrArg Subtype.val (hu _ _ (high _ i.property) (high _ j.property) eq.1 eq.2)
    · exact fun e => congrArg pos (Subtype.ext e)
  obtain ⟨f, inj, grade, keep, avoid⟩ :=
    fill sm pool pos Subtype.val agree (fun _ => rfl) hz
      (fun i => Set.disjoint_left.mp apart i.property)
  refine ⟨⟨H, f, inj, grade⟩, rfl, fun i hi => ⟨_, keep ⟨i, hi⟩⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, rfl⟩
  exact avoid a

namespace Diagram

/-- Realize a prescribed subdiagram at a specified position, in particular at
the distinguished arrow from the next level. -/
theorem extend_at (sm : C.SmallArrows 𝔠) (pool : Supplies h) (r : C.Diagram h) {H : ℕ}
    (a : C.Hom H r.level) :
    ∃ f : C.Arrow H → I, ∃ (inj : Function.Injective f) (grade : ∀ x, h (f x) = x.dst),
      (Diagram.mk H f inj grade).sub ⟨r.level, a⟩ = r := by
  have agree (x y : C.Arrow r.level) : C.front a x = C.front a y ↔ r.lab x = r.lab y := by
    rw [r.inj.eq_iff]
    exact ⟨fun e => le_antisymm ((C.front_le_iff _).mp e.le) ((C.front_le_iff _).mp e.ge),
      congrArg _⟩
  obtain ⟨f, inj, grade, keep, _⟩ :=
    fill sm pool (C.front a) r.lab agree r.grade (Z := ∅) (by simp) (by simp)
  refine ⟨f, inj, grade, ?_⟩
  have e : (fun x => f (C.front a x)) = r.lab := funext keep
  cases r
  simp only [sub, e]

end Diagram
end Halving.Diagrams.Levels
