/- Paper reference: Halving-and-doubling.latex, §4.
An external fibre at height h is the cyclic group of order 2^h. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Cyclic fibres and their incidence table

The coordinates here live in the ambient theory. Each site `i` of height `h i`
gives a cycle of size `2 ^ h i`. A marker `s` of level `t s` sees residues at
the smaller of the two levels. No choice of origins *inside* a symmetric
model is implicit in this presentation.
-/

namespace Halving.Cycles

universe u v

/-- The cycle at level `n`. -/
abbrev C (n : ℕ) := ZMod (2 ^ n)

/-- Site indices and coordinates on their cycles. -/
abbrev Point {I : Type u} (h : I → ℕ) := Σ i, C (h i)

/-- Possible entries at a given site and marker. -/
abbrev Entry {I : Type u} {S : Type v} (h : I → ℕ) (t : S → ℕ) (i : I) (s : S) :=
  C (min (h i) (t s))

/-- The total incidence table. -/
abbrev Table {I : Type u} {S : Type v} (h : I → ℕ) (t : S → ℕ) :=
  ∀ i s, Entry h t i s

/-- Reduction from the cycle of height `a` to what a level-`b` marker sees. -/
def reduce (a b : ℕ) : C a →+* C (min a b) :=
  ZMod.castHom (pow_dvd_pow 2 (min_le_left a b)) _

theorem reduce_injective {a b : ℕ} (hab : a ≤ b) :
    Function.Injective (reduce a b) := by
  suffices ∀ m, m = a → ∀ φ : C a →+* C m, Function.Injective φ from
    this _ (min_eq_left hab) _
  rintro m rfl φ
  have e : φ = RingHom.id (C m) := Subsingleton.elim _ _
  rw [e]
  exact Function.injective_id

theorem card_cycle (n : ℕ) : Fintype.card (C n) = 2 ^ n := ZMod.card _

/-- A step of size `2 ^ n` is visible on every strictly higher cycle. -/
theorem step_ne_zero {n a : ℕ} (ha : n < a) : ((↑(2 ^ n : ℕ)) : C a) ≠ 0 := by
  intro hz
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) ha).not_ge
    (Nat.le_of_dvd (Nat.pow_pos (by decide)) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- The same step is invisible to every marker at level at most `n`. -/
theorem reduce_step {a b n : ℕ} (hb : b ≤ n) :
    reduce a b (↑(2 ^ n : ℕ)) = 0 := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ ((min_le_right a b).trans hb)

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}

/-- Fibrewise translation in ambient coordinates. -/
def rotate (g : ∀ i, C (h i)) (x : Point h) : Point h :=
  ⟨x.1, x.2 + g x.1⟩

/-- Transport *between* tables under translation. -/
def shift (g : ∀ i, C (h i)) (f : Table h t) : Table h t :=
  fun i s => f i s + reduce _ _ (g i)

/-- The rotation supported at `i` with step `2 ^ n`. -/
noncomputable def step (h : I → ℕ) (i : I) (n : ℕ) (j : I) : C (h j) :=
  by
    classical
    exact if j = i then ↑(2 ^ n : ℕ) else 0

@[simp] theorem step_self (h : I → ℕ) (i : I) (n : ℕ) :
    step h i n i = ↑(2 ^ n : ℕ) := by simp [step]

theorem step_other {i j : I} (hji : j ≠ i) (h : I → ℕ) (n : ℕ) :
    step h i n j = 0 := by simp [step, hji]

theorem step_finite (h : I → ℕ) (i : I) (n : ℕ) :
    {j | step h i n j ≠ 0}.Finite := by
  apply (Set.finite_singleton i).subset
  intro j hj
  exact by_contra fun hji => hj (step_other hji h n)

theorem rotate_step_ne {i : I} {n : ℕ} (hi : n < h i) (k : C (h i)) :
    rotate (step h i n) ⟨i, k⟩ ≠ ⟨i, k⟩ := by
  intro he
  have e : k + step h i n i = k := eq_of_heq (Sigma.mk.inj he).2
  exact step_ne_zero hi (by simpa using e)

theorem rotate_step_fixed {i : I} {x : Point h} (hx : x.1 ≠ i) (n : ℕ) :
    rotate (step h i n) x = x := by
  simp [rotate, step_other hx]

theorem shift_step_eq (f : Table h t) (i j : I) {s : S} {n : ℕ} (hs : t s ≤ n) :
    shift (step h i n) f j s = f j s := by
  by_cases hj : j = i
  · subst j
    simp only [shift, step_self, reduce_step hs, add_zero]
  · simp [shift, step_other hj]

/-- The unboundedness of site heights already makes the set of coordinates infinite. -/
theorem infinite_point (unbounded : ∀ n, ∃ i, n < h i) : Infinite (Point h) := by
  have : Infinite I := by
    constructor
    intro hfin
    obtain ⟨n, hn⟩ := (Set.finite_range h).bddAbove
    obtain ⟨i, hi⟩ := unbounded n
    exact hi.not_ge (hn (Set.mem_range_self i))
  exact Infinite.of_injective (fun i => (⟨i, 0⟩ : Point h)) fun _ _ e => (Sigma.mk.inj e).1

/-- Coordinate of a point known to be in the fibre at `i`. -/
def coord (x : Point h) {i : I} (e : x.1 = i) : C (h i) := e ▸ x.2

@[simp] theorem mk_coord (x : Point h) {i : I} (e : x.1 = i) :
    (⟨i, coord x e⟩ : Point h) = x := by subst i; rfl

/-- The local action at one site applied to a single edge of an injective graph
forces its endpoint to be over the same site. -/
theorem same_site_of_rotated_edge {B : Type*} {f : B × Point h → Point h}
    (hf : Function.Injective f) {i : I} {n : ℕ} (hi : n < h i) {b : B} {k : C (h i)}
    (he : f (b, rotate (step h i n) ⟨i, k⟩) = rotate (step h i n) (f (b, ⟨i, k⟩))) :
    (f (b, ⟨i, k⟩)).1 = i := by
  by_contra hx
  rw [rotate_step_fixed hx] at he
  exact rotate_step_ne hi k (congrArg Prod.snd (hf he))

/-- Even one finite fibre which receives both of its copies precludes an injection. -/
theorem no_injective_of_preserves {f : Bool × Point h → Point h} (i : I)
    (hp : ∀ b k, (f (b, ⟨i, k⟩)).1 = i) : ¬Function.Injective f := by
  intro hf
  let g : Bool × C (h i) → C (h i) :=
    fun a => coord (f (a.1, ⟨i, a.2⟩)) (hp a.1 a.2)
  have hg : Function.Injective g := by
    rintro ⟨b, k⟩ ⟨b', k'⟩ e
    have e' := congrArg (fun l => (⟨i, l⟩ : Point h)) e
    simp only [g, mk_coord] at e'
    obtain ⟨hb, hk⟩ := Prod.mk.inj (hf e')
    exact Prod.ext hb (eq_of_heq (Sigma.mk.inj hk).2)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_bool, card_cycle] at hcard
  have : 0 < 2 ^ h i := Nat.pow_pos (by decide)
  omega

end Halving.Cycles
