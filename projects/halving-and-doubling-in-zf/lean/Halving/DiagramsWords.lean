/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Reduced typed words use direct-limit letters followed by an old arrow. -/

import Halving.DiagramsLetters

/-!
# A typed strict insertion

A word consists of finitely many direct-limit letters and one old arrow.
The only reduction uses a terminal old multiple of b. Once it takes place
its result ends below H, so every right continuation is old. Multiplication
is defined on strings first, then restricted to reduced strings.
-/

namespace Halving.Diagrams.Levels.Path

universe u

noncomputable section

variable {C : Levels.{u}} {h i j l r H k : ℕ} {a : C.Hom H (k + 1)}
    (P : Path a) (e : C.Hom (k + 1) k)

/-- A composable grouped string of letters followed by one old arrow. -/
inductive Raw : ℕ → ℕ → Type u where
  | old : {i j : ℕ} → C.Hom i j → Raw i j
  | cons : {i j : ℕ} → P.Letter i → Raw H j → Raw i j

namespace Raw

variable {P}

def length {i j : ℕ} : P.Raw i j → ℕ
  | old _ => 0
  | cons _ y => length y + 1

theorem down (w : P.Raw i j) : j ≤ i := by
  induction w with
  | old x => exact C.down x
  | cons s _ ih => exact ih.trans (P.source_le s)

/-- A strict drop prevents all subsequent letters. -/
theorem low {i : ℕ} (hi : i < H) (w : P.Raw i j) : ∃ v, w = old v := by
  cases w with
  | old x => exact ⟨x, rfl⟩
  | cons s _ => exact (hi.not_ge (P.source_le s)).elim

theorem below_old (w : P.Raw k j) : ∃ v, w = old v :=
  low (lt_of_lt_of_le (Nat.lt_succ_self k) (C.down a)) w

def oldAct (u : C.Hom h i) : P.Raw i j → P.Raw h j
  | old x => old (C.mul u x)
  | cons s y => cons (P.act u s) y

theorem oldAct_one (w : P.Raw i j) : oldAct (C.one i) w = w := by
  cases w with
  | old x => exact congrArg old (C.one_mul x)
  | cons s y => exact congrArg (fun t => cons t y) (P.act_one s)

theorem oldAct_assoc (x : C.Hom h i) (y : C.Hom i j) (w : P.Raw j l) :
    oldAct (C.mul x y) w = oldAct x (oldAct y w) := by
  cases w with
  | old u => exact congrArg old (C.assoc x y u)
  | cons s z => exact congrArg (fun t => cons t z) (P.act_assoc x y s)

theorem oldAct_injective (u : C.Hom h i) :
    Function.Injective (oldAct (P := P) (j := j) u) := by
  intro x y he
  cases x <;> cases y <;> simp only [oldAct, old.injEq, cons.injEq, reduceCtorEq] at he
  · exact congrArg old (C.cancel u he)
  · exact congrArg₂ cons (P.act_injective u he.1) he.2

/-- The condition that the suffix belongs to the old b-cone. -/
def redex (w : P.Raw H j) : Prop := ∃ u, w = old (C.mul (C.mul a e) u)

def reduced {i j : ℕ} : P.Raw i j → Prop
  | old _ => True
  | cons _ y => reduced y ∧ ¬redex e y

open Classical in
def prepend (s : P.Letter h) (w : P.Raw H j) : P.Raw h j :=
  if h : redex e w then old (C.mul (P.exit e s) (choose h)) else cons s w

theorem prepend_keep (s : P.Letter h) {w : P.Raw H j} (hw : ¬redex e w) :
    prepend e s w = cons s w := dite_eq_right hw

theorem prepend_exit (s : P.Letter h) (u : C.Hom k j) :
    prepend e s (old (C.mul (C.mul a e) u)) = old (C.mul (P.exit e s) u) := by
  have h : redex (P := P) e (old (C.mul (C.mul a e) u)) := ⟨u, rfl⟩
  have he := C.cancel (C.mul a e) (old.inj (Classical.choose_spec h))
  rw [prepend, dite_eq_left h, ← he]

theorem prepend_injective (s : P.Letter h) :
    Function.Injective (prepend (P := P) (j := j) e s) := by
  intro x y he
  by_cases hx : redex e x
  · obtain ⟨u, rfl⟩ := hx
    rw [prepend_exit] at he
    by_cases hy : redex e y
    · obtain ⟨v, rfl⟩ := hy
      rw [prepend_exit] at he
      rw [C.cancel (P.exit e s) (old.inj he)]
    · rw [prepend_keep e s hy] at he
      cases he
  · rw [prepend_keep e s hx] at he
    by_cases hy : redex e y
    · obtain ⟨v, rfl⟩ := hy
      rw [prepend_exit] at he
      cases he
    · rw [prepend_keep e s hy] at he
      exact (cons.inj he).2

theorem oldAct_prepend (x : C.Hom h i) (s : P.Letter i) (w : P.Raw H j) :
    oldAct x (prepend e s w) = prepend e (P.act x s) w := by
  by_cases hw : redex e w
  · obtain ⟨u, rfl⟩ := hw
    rw [prepend_exit, prepend_exit, oldAct, act_exit, C.assoc]
  · rw [prepend_keep e s hw, prepend_keep e _ hw]; rfl

/-- Left multiplication consumes the grouped string from right to left. -/
def mul {h : ℕ} : P.Raw h i → P.Raw i j → P.Raw h j
  | old u, w => oldAct u w
  | cons s y, w => prepend e s (mul y w)

theorem oldAct_mul (x : C.Hom h i) (y : P.Raw i j) (w : P.Raw j l) :
    mul e (oldAct x y) w = oldAct x (mul e y w) := by
  cases y with
  | old y => exact oldAct_assoc x y w
  | cons s y => exact (oldAct_prepend e x s (mul e y w)).symm

theorem prepend_mul (s : P.Letter h) (y : P.Raw H i) (w : P.Raw i j) :
    mul e (prepend e s y) w = prepend e s (mul e y w) := by
  by_cases hy : redex e y
  · obtain ⟨u, rfl⟩ := hy
    have hi : i < H := lt_of_le_of_lt (C.down u)
      (lt_of_lt_of_le (Nat.lt_succ_self k) (C.down a))
    obtain ⟨v, rfl⟩ := low hi w
    rw [prepend_exit, mul, oldAct, mul, oldAct, C.assoc, C.assoc, prepend_exit]
  · rw [prepend_keep e s hy]; rfl

theorem assoc (x : P.Raw h i) (y : P.Raw i j) (z : P.Raw j l) :
    mul e (mul e x y) z = mul e x (mul e y z) := by
  induction x with
  | old x => exact oldAct_mul e x y z
  | cons s t ih =>
    rw [mul, prepend_mul, ih, mul]

theorem cancel (x : P.Raw h i) : Function.Injective (mul (P := P) (j := j) e x) := by
  induction x with
  | old u => exact oldAct_injective u
  | cons s t ih => exact (prepend_injective e s).comp ih

theorem reduced_oldAct (u : C.Hom h i) {w : P.Raw i j} (hw : reduced e w) :
    reduced e (oldAct u w) := by
  cases w <;> exact hw

theorem reduced_prepend (s : P.Letter h) {w : P.Raw H j} (hw : reduced e w) :
    reduced e (prepend e s w) := by
  by_cases he : redex e w
  · obtain ⟨u, rfl⟩ := he
    rw [prepend_exit]
    exact True.intro
  · rw [prepend_keep e s he]
    exact ⟨hw, he⟩

theorem reduced_mul (x : P.Raw h i) {y : P.Raw i j} (hy : reduced e y) :
    reduced e (mul e x y) := by
  induction x with
  | old u => exact reduced_oldAct e u hy
  | cons s _ ih => exact reduced_prepend e s (ih hy)

theorem mul_one {w : P.Raw i j} (hw : reduced e w) :
    mul e w (old (C.one j)) = w := by
  induction w with
  | old x => exact congrArg old (C.mul_one x)
  | cons s y ih =>
    change reduced e y ∧ ¬redex e y at hw
    rw [mul, ih hw.1, prepend_keep e s hw.2]

theorem conical (x y : P.Raw h h) (hxy : mul e x y = old (C.one h)) :
    x = old (C.one h) := by
  cases x with
  | old x =>
    cases y with
    | old y => exact congrArg old (C.conical x y (old.inj hxy))
    | cons _ _ => cases hxy
  | cons s t =>
    rw [mul] at hxy
    by_cases ht : redex e (mul e t y)
    · obtain ⟨u, _⟩ := ht
      exact ((P.exit_not_loop s).not_ge (C.down u)).elim
    · rw [prepend_keep e s ht] at hxy
      cases hxy

/-- Right factors between old arrows are still old. -/
theorem old_factor {x : C.Hom h i} {y : C.Hom h j} {w : P.Raw i j}
    (he : mul e (old x) w = old y) : ∃ v, w = old v ∧ C.mul x v = y := by
  cases w with
  | old v => exact ⟨v, rfl, old.inj he⟩
  | cons _ _ => cases he

/-- If the head is consumed, the suffix became an old multiple of b.
Otherwise the first letter is unchanged. -/
theorem head_cases (s : P.Letter h) (y : P.Raw H i) (w : P.Raw i j) :
    mul e (cons s y) w = cons s (mul e y w) ∨
    ∃ u : C.Hom k j, mul e y w = old (C.mul (C.mul a e) u) ∧
      mul e (cons s y) w = old (C.mul (P.exit e s) u) := by
  by_cases hy : redex e (mul e y w)
  · obtain ⟨u, hu⟩ := hy
    exact Or.inr ⟨u, hu, by rw [mul, hu, prepend_exit]⟩
  · exact Or.inl (prepend_keep e s hy)

/-- Decode a string whose source is H, to count all possible suffixes. -/
def unpack : List (P.Letter H) × C.Hom H j → P.Raw H j :=
  fun p => p.1.foldr cons (old p.2)

theorem unpack_surjective : Function.Surjective (unpack (P := P) (j := j)) := by
  intro w
  suffices ∀ {i} (z : P.Raw i j) (h : i = H), ∃ p, unpack p = h ▸ z from this w rfl
  clear w
  intro i z
  induction z with
  | old x =>
    intro h
    subst h
    exact ⟨([], x), rfl⟩
  | cons s y ih =>
    intro h
    obtain ⟨⟨L, u⟩, he⟩ := ih rfl
    subst h
    exact ⟨(s :: L, u), congrArg (cons s) he⟩

theorem countable [Countable (C.Hom h i)] [Countable (C.Hom H i)]
    [Countable (C.Hom h H)] [Countable (C.Hom H H)] :
    Countable (P.Raw h i) := by
  let f : C.Hom h i ⊕ (P.Letter h × (List (P.Letter H) × C.Hom H i)) → P.Raw h i :=
    Sum.elim old (fun p => cons p.1 (unpack p.2))
  suffices Function.Surjective f from this.countable
  intro w
  cases w with
  | old u => exact ⟨Sum.inl u, rfl⟩
  | cons s y =>
    obtain ⟨p, rfl⟩ := unpack_surjective y
    exact ⟨Sum.inr (s, p), rfl⟩

end Raw
/-- The actual extended category. Its arrows are reduced strings. -/
def expanded : Levels.{u} where
  Hom h i := {w : P.Raw h i // w.reduced e}
  one h := ⟨Raw.old (C.one h), True.intro⟩
  mul x y := ⟨x.val.mul e y.val, Raw.reduced_mul e x.val y.property⟩
  one_mul x := Subtype.ext (Raw.oldAct_one x.val)
  mul_one x := Subtype.ext (Raw.mul_one e x.property)
  assoc x y z := Subtype.ext (Raw.assoc e x.val y.val z.val)
  cancel x _ _ he := Subtype.ext (Raw.cancel e x.val (congrArg Subtype.val he))
  down x := Raw.down x.val
  conical x y he := Subtype.ext (Raw.conical e x.val y.val (congrArg Subtype.val he))

theorem expanded_countable [Countable (C.Hom h i)] [Countable (C.Hom H i)]
    [Countable (C.Hom h H)] [Countable (C.Hom H H)] :
    Countable ((P.expanded e).Hom h i) := by
  let _ := Raw.countable (P := P) (h := h) (i := i)
  exact inferInstanceAs (Countable {w : P.Raw h i // w.reduced e})

def old (u : C.Hom h i) : (P.expanded e).Hom h i := ⟨Raw.old u, True.intro⟩

def includeOld (u : C.Arrow h) : (P.expanded e).Arrow h := ⟨u.dst, P.old e u.val⟩

theorem old_injective : Function.Injective (P.old (h := h) (i := i) e) := by
  intro u v he
  exact Raw.old.inj (P := P) (congrArg Subtype.val he)

theorem old_mul (u : C.Hom h i) (v : C.Hom i j) :
    (P.expanded e).mul (P.old e u) (P.old e v) = P.old e (C.mul u v) := rfl

theorem old_factors {x : C.Hom h i} {y : C.Hom h j} {w : (P.expanded e).Hom i j}
    (he : (P.expanded e).mul (P.old e x) w = P.old e y) :
    ∃ v, P.old e v = w ∧ C.mul x v = y := by
  obtain ⟨v, hw, hv⟩ := Raw.old_factor (P := P) e (x := x) (y := y) (w := w.val)
    (congrArg Subtype.val he)
  exact ⟨v, Subtype.ext hw.symm, hv⟩

theorem old_le_iff {u v : C.Arrow h} :
    P.includeOld e u ≤ P.includeOld e v ↔ u ≤ v := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, _, hv⟩ := P.old_factors e (x := u.val) (y := v.val) (w := w) hw
    exact ⟨v, hv⟩
  · rintro ⟨t, ht⟩
    exact ⟨P.old e t, congrArg (P.old e) ht⟩

/-- The new generators are letters with the terminal identity. -/
def gen (i : ℕ) : (P.expanded e).Hom H H :=
  ⟨Raw.cons (P.p i) (Raw.old (C.one H)), True.intro, by
    rintro ⟨u, _⟩
    exact (lt_of_lt_of_le (Nat.lt_succ_self k) (C.down a)).not_ge (C.down u)⟩

theorem gen_step {i j : ℕ} (hij : i ≤ j) :
    (P.expanded e).mul (P.old e (P.step hij)) (P.gen e j) = P.gen e i := by
  apply Subtype.ext
  exact congrArg (fun s => Raw.cons s (Raw.old (C.one H))) (P.p_step hij)

theorem gen_factor (i : ℕ) :
    (P.expanded e).mul (P.old e (P.n i)) (P.gen e i) = P.gen e 0 := by
  simpa only [P.step_zero] using P.gen_step e (Nat.zero_le i)

theorem gen_exit (i : ℕ) :
    (P.expanded e).mul (P.gen e i) (P.old e (C.mul a e)) =
      P.old e (C.mul (P.tail i) e) := by
  apply Subtype.ext
  change Raw.prepend e (P.p i) (Raw.old (C.mul (C.one H) (C.mul a e))) = _
  rw [C.one_mul]
  have h := Raw.prepend_exit e (P.p i) (C.one k)
  rw [C.mul_one, C.mul_one, P.p_exit] at h
  exact h

theorem gen_fixes :
    (P.expanded e).mul (P.gen e 0) (P.old e (C.mul a e)) = P.old e (C.mul a e) := by
  rw [P.gen_exit, ← P.p_exit, P.p_zero_exit]

end
end Halving.Diagrams.Levels.Path
