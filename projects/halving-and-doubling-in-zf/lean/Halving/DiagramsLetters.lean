/- Paper reference: Halving-and-doubling.latex, Appendix A.2, (9).
The direct limit of old coefficients encodes the first family of relations. -/

import Halving.Diagrams

/-!
# Direct-limit letters for a typed insertion

Products are written in traversal order. Levels start at zero, so an
arrow with target `k + 1` can always be followed by a strict drop to `k`.
The transition maps of the direct limit multiply on the right and can
identify distinct arrows. Only cancellation of *left* factors is used.
-/

namespace Halving.Diagrams

universe u

/-- The old category, indexed by source and target levels. -/
structure Levels where
  Hom : ℕ → ℕ → Type u
  one : ∀ h, Hom h h
  mul : ∀ {h k l}, Hom h k → Hom k l → Hom h l
  one_mul : ∀ {h k} (x : Hom h k), mul (one h) x = x
  mul_one : ∀ {h k} (x : Hom h k), mul x (one k) = x
  assoc : ∀ {h k l r} (x : Hom h k) (y : Hom k l) (z : Hom l r),
    mul (mul x y) z = mul x (mul y z)
  cancel : ∀ {h k l} (x : Hom h k) {y z : Hom k l}, mul x y = mul x z → y = z
  down : ∀ {h k}, Hom h k → k ≤ h
  conical : ∀ {h} (x y : Hom h h), mul x y = one h → x = one h

namespace Levels

variable (C : Levels.{u}) {H h k l r : ℕ}

/-- All arrow positions in a diagram with root level `h`. -/
structure Arrow (h : ℕ) where
  dst : ℕ
  val : C.Hom h dst

/-- Prefix order on positions with a common source. -/
instance (h : ℕ) : PartialOrder (C.Arrow h) where
  le x y := ∃ t, C.mul x.val t = y.val
  le_refl x := ⟨C.one _, C.mul_one _⟩
  le_trans x y z := by
    rintro ⟨t, ht⟩ ⟨u, hu⟩
    exact ⟨C.mul t u, by rw [← C.assoc, ht, hu]⟩
  le_antisymm x y := by
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    rintro ⟨t, ht⟩ ⟨u, hu⟩
    have he : i = j := le_antisymm (C.down u) (C.down t)
    subst j
    change C.mul x t = y at ht
    change C.mul y u = x at hu
    have htu : C.mul t u = C.one i :=
      C.cancel x (by rw [← C.assoc, ht, hu, C.mul_one])
    rw [C.conical t u htu, C.mul_one] at ht
    rw [ht]

variable {C}

/-- The prefix test with the types of both arrows visible. -/
theorem le_iff {x : C.Hom h k} {y : C.Hom h l} :
    (Arrow.mk k x : C.Arrow h) ≤ Arrow.mk l y ↔ ∃ t, C.mul x t = y := Iff.rfl

/-- An increasing sequence of loops at H below the chosen arrow a. -/
structure Path (a : C.Hom H (k + 1)) where
  n : ℕ → C.Hom H H
  start : n 0 = C.one H
  inc : ∀ ⦃i j⦄, i ≤ j → ∃ d, C.mul (n i) d = n j
  bound : ∀ i, ∃ c, C.mul (n i) c = a

noncomputable section

namespace Path

variable {a : C.Hom H (k + 1)} (P : Path a)

/-- The right factor between two stages. -/
def step {i j : ℕ} (hij : i ≤ j) := Classical.choose (P.inc hij)

/-- The remaining path to a. -/
def tail (i : ℕ) := Classical.choose (P.bound i)

theorem n_step {i j : ℕ} (hij : i ≤ j) : C.mul (P.n i) (P.step hij) = P.n j :=
  Classical.choose_spec (P.inc hij)

theorem n_tail (i : ℕ) : C.mul (P.n i) (P.tail i) = a :=
  Classical.choose_spec (P.bound i)

theorem step_refl (i : ℕ) : P.step (le_refl i) = C.one H :=
  C.cancel (P.n i) (by rw [n_step, C.mul_one])

theorem step_zero (i : ℕ) : P.step (Nat.zero_le i) = P.n i := by
  simpa only [P.start, C.one_mul] using P.n_step (Nat.zero_le i)

theorem step_comp {i j t : ℕ} (hij : i ≤ j) (hjt : j ≤ t) :
    C.mul (P.step hij) (P.step hjt) = P.step (hij.trans hjt) :=
  C.cancel (P.n i) (by rw [← C.assoc, n_step, n_step, n_step])

theorem step_tail {i j : ℕ} (hij : i ≤ j) :
    C.mul (P.step hij) (P.tail j) = P.tail i :=
  C.cancel (P.n i) (by rw [← C.assoc, n_step, n_tail, n_tail])

/-- Two coefficients determine the same letter when they agree at a
common later stage, even if right multiplication is noninjective. -/
def letterSetoid (h : ℕ) : Setoid (ℕ × C.Hom h H) where
  r x y := ∃ t, ∃ hx : x.1 ≤ t, ∃ hy : y.1 ≤ t,
    C.mul x.2 (P.step hx) = C.mul y.2 (P.step hy)
  iseqv := by
    constructor
    · exact fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩
    · rintro x y ⟨t, hx, hy, e⟩
      exact ⟨t, hy, hx, e.symm⟩
    · rintro x y z ⟨t, hx, hy, e⟩ ⟨r, h'y, hz, f⟩
      obtain ⟨j, ht, hr⟩ := exists_ge_ge t r
      refine ⟨j, hx.trans ht, hz.trans hr, ?_⟩
      rw [← P.step_comp hx ht, ← C.assoc, e, C.assoc, P.step_comp]
      rw [← P.step_comp hz hr, ← C.assoc, ← f, C.assoc, P.step_comp]

abbrev Letter (h : ℕ) := Quotient (P.letterSetoid h)

def letter (i : ℕ) (x : C.Hom h H) : P.Letter h := Quotient.mk _ (i, x)

theorem letter_eq {i j : ℕ} {x y : C.Hom h H} :
    P.letter i x = P.letter j y ↔ ∃ t, ∃ hi : i ≤ t, ∃ hj : j ≤ t,
      C.mul x (P.step hi) = C.mul y (P.step hj) := Quotient.eq

theorem advance {i j : ℕ} (hij : i ≤ j) (x : C.Hom h H) :
    P.letter j (C.mul x (P.step hij)) = P.letter i x :=
  P.letter_eq.mpr ⟨j, le_rfl, hij, by rw [P.step_refl, C.mul_one]⟩

/-- Prepend an old arrow to a letter. -/
def act (u : C.Hom h l) : P.Letter l → P.Letter h :=
  Quotient.lift (fun x => P.letter x.1 (C.mul u x.2)) (by
    rintro x y ⟨t, hx, hy, e⟩
    exact P.letter_eq.mpr ⟨t, hx, hy, by rw [C.assoc, C.assoc, e]⟩)

theorem act_injective (u : C.Hom h l) : Function.Injective (P.act u) := by
  intro s t
  induction s using Quotient.inductionOn with
  | h x =>
    induction t using Quotient.inductionOn with
    | h y =>
      intro he
      obtain ⟨j, hx, hy, e⟩ := (P.letter_eq (x := C.mul u x.2) (y := C.mul u y.2)
        (i := x.1) (j := y.1)).mp he
      rw [C.assoc, C.assoc] at e
      exact P.letter_eq.mpr ⟨j, hx, hy, C.cancel u e⟩

/-- The arrow just above the strict exit. -/
def margin : P.Letter h → C.Hom h (k + 1) :=
  Quotient.lift (fun x => C.mul x.2 (P.tail x.1)) (by
    rintro x y ⟨t, hx, hy, e⟩
    rw [← P.step_tail hx, ← C.assoc, e, C.assoc, P.step_tail])

theorem act_margin (u : C.Hom h l) (s : P.Letter l) :
    P.margin (P.act u s) = C.mul u (P.margin s) := by
  induction s using Quotient.inductionOn with
  | h x => exact C.assoc u x.2 (P.tail x.1)

theorem act_one (s : P.Letter h) : P.act (C.one h) s = s := by
  induction s using Quotient.inductionOn with
  | h x => exact congrArg (P.letter x.1) (C.one_mul x.2)

theorem act_assoc (u : C.Hom h l) (v : C.Hom l r) (s : P.Letter r) :
    P.act (C.mul u v) s = P.act u (P.act v s) := by
  induction s using Quotient.inductionOn with
  | h x => exact congrArg (P.letter x.1) (C.assoc u v x.2)

theorem source_le (s : P.Letter h) : H ≤ h := by
  induction s using Quotient.inductionOn with
  | h x => exact C.down x.2

/-- The old divisors of a letter. -/
def divisors (s : P.Letter h) : Set (C.Arrow h) :=
  {u | ∃ t, P.act u.val t = s}

theorem divisors_lower (s : P.Letter h) : IsLowerSet (P.divisors s) := by
  rintro x y ⟨v, hv⟩ ⟨t, ht⟩
  exact ⟨P.act v t, by rw [← P.act_assoc, hv, ht]⟩

theorem divisors_bound (s : P.Letter h) {u : C.Arrow h} (hu : u ∈ P.divisors s) :
    u ≤ Arrow.mk (k+1) (P.margin s) := by
  obtain ⟨t, rfl⟩ := hu
  exact ⟨P.margin t, (P.act_margin u.val t).symm⟩

/-- A prefix of the letter is a prefix of some later coefficient. -/
theorem divides_letter_iff (u : C.Arrow h) (i : ℕ) (x : C.Hom h H) :
    u ∈ P.divisors (P.letter i x) ↔
      ∃ j, ∃ hij : i ≤ j, u ≤ Arrow.mk H (C.mul x (P.step hij)) := by
  constructor
  · rintro ⟨t, ht⟩
    induction t using Quotient.inductionOn with
    | h y =>
      obtain ⟨j, h₁, h₂, e⟩ :=
        (P.letter_eq (x := C.mul u.val y.2) (i := y.1)).mp ht
      exact ⟨j, h₂, C.mul y.2 (P.step h₁), by rw [← C.assoc]; exact e⟩
  · rintro ⟨j, hij, v, hv⟩
    refine ⟨P.letter j v, ?_⟩
    change P.letter j (C.mul u.val v) = _
    change C.mul u.val v = C.mul x (P.step hij) at hv
    rw [hv, P.advance]

theorem divisors_directed (s : P.Letter h) : DirectedOn (· ≤ ·) (P.divisors s) := by
  induction s using Quotient.inductionOn with
  | h y =>
    intro u hu v hv
    obtain ⟨i, hi, u', hu'⟩ := (P.divides_letter_iff _ y.1 y.2).mp hu
    obtain ⟨j, hj, v', hv'⟩ := (P.divides_letter_iff _ y.1 y.2).mp hv
    change C.mul u.val u' = C.mul y.2 (P.step hi) at hu'
    change C.mul v.val v' = C.mul y.2 (P.step hj) at hv'
    obtain ⟨t, hit, hjt⟩ := exists_ge_ge i j
    let z : C.Arrow h := Arrow.mk H (C.mul y.2 (P.step (hi.trans hit)))
    refine ⟨z, (P.divides_letter_iff _ y.1 y.2).mpr ⟨t, hi.trans hit, le_rfl⟩,
      ⟨C.mul u' (P.step hit), ?_⟩, ⟨C.mul v' (P.step hjt), ?_⟩⟩
    · rw [← C.assoc, hu', C.assoc, P.step_comp]
    · rw [← C.assoc, hv', C.assoc, P.step_comp]

/-- The generator at a path position and its required first relation. -/
def p (i : ℕ) := P.letter i (C.one H)

theorem p_step {i j : ℕ} (hij : i ≤ j) : P.act (P.step hij) (P.p j) = P.p i := by
  change P.letter j (C.mul (P.step hij) (C.one H)) = _
  rw [C.mul_one]
  simpa only [C.one_mul, p] using P.advance hij (C.one H)

theorem p_zero (i : ℕ) : P.act (P.n i) (P.p i) = P.p 0 :=
  by simpa only [P.step_zero] using P.p_step (Nat.zero_le i)

/-- The coefficient ideal of the inserted loop. -/
theorem p_divisors (u : C.Arrow H) :
    u ∈ P.divisors (P.p 0) ↔ ∃ i, u ≤ Arrow.mk H (P.n i) := by
  constructor
  · intro hu
    obtain ⟨i, hi, h⟩ := (P.divides_letter_iff _ 0 (C.one H)).mp hu
    exact ⟨i, by simpa only [C.one_mul, P.step_zero] using h⟩
  · rintro ⟨i, hi⟩
    exact P.divisors_lower _ hi ⟨P.p i, P.p_zero i⟩

variable (e : C.Hom (k + 1) k)

/-- A reduction consumes a letter only at this strict exit. -/
def exit (s : P.Letter h) : C.Hom h k := C.mul (P.margin s) e

theorem act_exit (u : C.Hom h l) (s : P.Letter l) :
    P.exit e (P.act u s) = C.mul u (P.exit e s) := by
  rw [exit, P.act_margin, C.assoc]; rfl

theorem p_exit (i : ℕ) : P.exit e (P.p i) = C.mul (P.tail i) e := by
  change C.mul (C.mul (C.one H) (P.tail i)) e = _
  rw [C.one_mul]

theorem p_zero_exit : P.exit e (P.p 0) = C.mul a e := by
  have h : P.tail 0 = a := by simpa only [P.start, C.one_mul] using P.n_tail 0
  rw [p_exit, h]

theorem margin_lt_exit (s : P.Letter h) :
    (Arrow.mk (k+1) (P.margin s) : C.Arrow h) < Arrow.mk k (P.exit e s) := by
  refine lt_of_le_not_ge ⟨e, rfl⟩ ?_
  rintro ⟨u, _⟩
  exact Nat.not_succ_le_self k (C.down u)

theorem exit_not_loop (s : P.Letter h) : k < h :=
  lt_of_lt_of_le (Nat.lt_succ_self k) (C.down (P.margin s))

theorem letters_countable [Countable (C.Hom h H)] : Countable (P.Letter h) :=
  inferInstance

end Path
end
end Levels
end Halving.Diagrams
