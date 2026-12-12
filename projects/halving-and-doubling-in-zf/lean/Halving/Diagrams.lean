/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Countable-stage hypotheses imply the loop-ideal countability in the diagram lemma. -/

import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFounded

/-!
# The countable stages in the diagram construction

Work in the prefix order, with all arrows already present. The birth stage
of an arrow is the first stage containing it. A strict insertion has two
features. An extension which stays new keeps the first letter and hence
its old divisors. If the first letter disappears, the extension passes
through a least old extension strictly above a bound on the old divisors.

We derive countability of the bounded directed families of loops, the
existence of cofinal sequences of loop prefixes and permanence of the
prescribed cone intersections. All the stage hypotheses concern individual
arrows, so the countability proof also applies to newly added families.
-/

namespace Halving.Diagrams

universe u v

variable {A : Type u} [PartialOrder A] {I : Type v} [LinearOrder I]

/-- Conditional join, expressed without choosing joins of incompatible pairs. -/
structure Joins (x y z : A) : Prop where
  left : x ≤ z
  right : y ≤ z
  least : ∀ ⦃w⦄, x ≤ w → y ≤ w → z ≤ w

theorem Joins.symm {x y z : A} (j : Joins x y z) : Joins y x z :=
  ⟨j.right, j.left, fun _ hy hx => j.least hx hy⟩

/-- The first old extension of a new word. -/
structure Gate (birth : A → I) (x g : A) : Prop where
  old : birth g < birth x
  extends_word : x ≤ g
  least : ∀ ⦃t⦄, birth t < birth x → x ≤ t → g ≤ t

/-- The hypotheses checked at each successor stage. At an amalgamation
there are no old extensions of new arrows, so the exit clause is vacuous. -/
structure Stages (birth : A → I) (loop : A → Prop) : Prop where
  small : ∀ x, {t | birth t ≤ birth x}.Countable
  loop_prefix : ∀ ⦃x y⦄, x ≤ y → loop y → loop x
  joins : ∀ ⦃x y w⦄, x ≤ w → y ≤ w →
    ∃ z, Joins x y z ∧ birth z ≤ max (birth x) (birth y)
  same_head : ∀ ⦃x z t⦄, x ≤ z → birth z = birth x →
    birth t < birth x → t ≤ z → t ≤ x
  exit : ∀ ⦃x y⦄, x ≤ y → birth y < birth x →
    ∃ g k, Gate birth x g ∧ ¬loop g ∧ birth k < birth x ∧ k < g ∧
      ∀ ⦃t⦄, birth t < birth x → t ≤ x → t ≤ k

variable {birth : A → I} {loop : A → Prop}

namespace Stages

variable (D : Stages birth loop)

include D

/-- A loop acquires no divisors at later stages. -/
theorem loop_birth {x y : A} (h : x ≤ y) (hy : loop y) : birth x ≤ birth y := by
  by_contra! he
  obtain ⟨_, _, hg, hn, _⟩ := D.exit h he
  exact hn (D.loop_prefix (hg.least he h) hy)

/-- Every individual loop therefore has countably many prefixes. -/
theorem loop_prefixes {y : A} (hy : loop y) : {x | x ≤ y}.Countable :=
  (D.small y).mono fun _ hx => D.loop_birth hx hy

/-- An old divisor of a loop extension was already a divisor of the word.
The extension may be arbitrarily late. It suffices to look at the join. -/
theorem old_of_loop {x t w : A} (ht : birth t < birth x) (hxw : x ≤ w)
    (htw : t ≤ w) (hw : loop w) : t ≤ x := by
  obtain ⟨z, j, hz⟩ := D.joins hxw htw
  rw [max_eq_left ht.le] at hz
  have hl : loop z := D.loop_prefix (j.least hxw htw) hw
  exact D.same_head j.left (le_antisymm hz (D.loop_birth j.left hl)) ht j.right

/-- Any intersection with an old cone not containing the word passes
through its gate, including intersections formed at later stages. -/
theorem gate_le {x g t w : A} (hg : Gate birth x g) (ht : birth t < birth x)
    (hn : ¬ t ≤ x) (hx : x ≤ w) (hw : t ≤ w) : g ≤ w := by
  obtain ⟨z, j, hz⟩ := D.joins hx hw
  rw [max_eq_left ht.le] at hz
  have hold : birth z < birth x := hz.lt_of_ne
    fun e => hn (D.same_head j.left e ht j.right)
  exact (hg.least hold j.left).trans (j.least hx hw)

/-- Close a countable set under all earlier stages and under one witness
to failure of each proposed bound. -/
theorem reflecting_cut (a : A) (U : Set A) :
    ∃ M : Set A, M.Countable ∧ a ∈ M ∧
      (∀ ⦃t x⦄, t ∈ M → x ∉ M → birth t < birth x) ∧
      ∀ ⦃t⦄, t ∈ M → (∀ x ∈ U ∩ M, x ≤ t) → ∀ x ∈ U, x ≤ t := by
  classical
  have ex (t : A) : ∃ w : A, (¬ ∀ x ∈ U, x ≤ t) → w ∈ U ∧ ¬ w ≤ t := by
    by_cases h : ∀ x ∈ U, x ≤ t
    · exact ⟨a, fun hn => (hn h).elim⟩
    push Not at h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, fun _ => hw⟩
  obtain ⟨w, hw⟩ := Classical.skolem.mp ex
  let F (t : A) := {x | birth x ≤ birth t} ∪ {w t}
  let C : ℕ → Set A := Nat.rec {a} fun _ S => ⋃ t ∈ S, F t
  have smallC (n : ℕ) : (C n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton a
    | succ n ih =>
      exact ih.biUnion fun t _ => (D.small t).union (Set.countable_singleton (w t))
  let M := ⋃ n, C n
  have closed {t : A} (ht : t ∈ M) : F t ⊆ M := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact fun _ hx => Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion₂.mpr ⟨t, hn, hx⟩⟩
  refine ⟨M, Set.countable_iUnion smallC, Set.mem_iUnion.mpr ⟨0, rfl⟩, ?_, ?_⟩
  · exact fun _ _ ht hx => lt_of_not_ge (fun h => hx (closed ht (Or.inl h)))
  · intro t ht hb
    by_contra hn
    exact (hw t hn).2 (hb (w t) ⟨(hw t hn).1, closed ht (Or.inr rfl)⟩)

variable [WellFoundedLT I]

/-- Iterate the old gate until we reach a given initial segment. -/
theorem cut_gate {M : Set A} (cut : ∀ ⦃t x⦄, t ∈ M → x ∉ M → birth t < birth x)
    {a : A} (ha : a ∈ M) {x : A} (hx : x ≤ a) :
    ∃ v ∈ M, x ≤ v ∧ ∀ t ∈ M, x ≤ t → v ≤ t := by
  induction hi : birth x using WellFoundedLT.induction generalizing x with
  | ind i ih =>
    by_cases hm : x ∈ M
    · exact ⟨x, hm, le_rfl, fun _ _ h => h⟩
    obtain ⟨g, _, hg, _⟩ := D.exit hx (cut ha hm)
    obtain ⟨v, hv, hgv, least⟩ :=
      ih (birth g) (hi ▸ hg.old) (hg.least (cut ha hm) hx) rfl
    exact ⟨v, hv, hg.extends_word.trans hgv,
      fun t ht hxt => least t ht (hg.least (cut ht hm) hxt)⟩

/-- Descend in stage of birth while staying strictly below the chosen
upper bound. At every descent the old divisors are still bounded. -/
theorem lower_bound_in_cut {M : Set A}
    (cut : ∀ ⦃t x⦄, t ∈ M → x ∉ M → birth t < birth x)
    {v : A} (hv : v ∈ M) {U : Set A} {y : A}
    (hy : y < v) (hU : ∀ t ∈ U ∩ M, t ≤ y) :
    ∃ z ∈ M, z < v ∧ ∀ t ∈ U ∩ M, t ≤ z := by
  induction hi : birth y using WellFoundedLT.induction generalizing y with
  | ind i ih =>
    by_cases hm : y ∈ M
    · exact ⟨y, hm, hy, hU⟩
    obtain ⟨g, k, hg, _, hk, hkg, bound⟩ := D.exit hy.le (cut hv hm)
    have hkv : k < v := hkg.trans_le (hg.least (cut hv hm) hy.le)
    exact ih (birth k) (hi ▸ hk) hkv
      (fun t ht => bound (cut ht.2 hm) (hU t ht)) rfl

/-- Clause 4 of the diagram lemma. Downward closure is unnecessary here. -/
theorem countable_loops {a : A} {U : Set A} (directed : DirectedOn (· ≤ ·) U)
    (bounded : ∀ x ∈ U, x ≤ a) (loops : ∀ x ∈ U, loop x) : U.Countable := by
  obtain ⟨M, small, ha, cut, reflect⟩ := D.reflecting_cut a U
  refine small.mono ?_
  intro x hx
  by_contra hm
  have hb (t : A) (ht : t ∈ U ∩ M) : t ≤ x := by
    obtain ⟨w, hw, hxw, htw⟩ := directed x hx t ht.1
    exact D.old_of_loop (cut ht.2 hm) hxw htw (loops w hw)
  obtain ⟨v, hv, hxv, least⟩ := D.cut_gate cut ha (bounded x hx)
  have hlt : x < v := hxv.lt_of_ne (fun e => hm (e ▸ hv))
  obtain ⟨z, hz, hzv, bound⟩ := D.lower_bound_in_cut cut hv hlt hb
  exact hzv.not_ge (least z hz (reflect hz bound x hx))

/-- Enumerate a directed family by a cofinal increasing sequence starting
at a specified member. The identity can be used as its first term. -/
theorem cofinal_sequence {a e : A} {U : Set A} (he : e ∈ U)
    (directed : DirectedOn (· ≤ ·) U)
    (bounded : ∀ x ∈ U, x ≤ a) (loops : ∀ x ∈ U, loop x) :
    ∃ n : ℕ → A, n 0 = e ∧ Monotone n ∧ (∀ i, n i ∈ U) ∧
      ∀ x ∈ U, ∃ i, x ≤ n i := by
  classical
  obtain ⟨f, hf⟩ := (D.countable_loops directed bounded loops).exists_eq_range ⟨e, he⟩
  have member (i : ℕ) : f i ∈ U := by rw [hf]; exact ⟨i, rfl⟩
  have ex (i : ℕ) (x : U) : ∃ z : U, x.val ≤ z.val ∧ f i ≤ z.val := by
    obtain ⟨z, hz, hxz, hfz⟩ := directed x.val x.property (f i) (member i)
    exact ⟨⟨z, hz⟩, hxz, hfz⟩
  let step (i : ℕ) (x : U) := Classical.choose (ex i x)
  let p : ℕ → U := Nat.rec ⟨e, he⟩ step
  refine ⟨fun i => (p i).val, rfl, monotone_nat_of_le_succ ?_, fun i => (p i).property, ?_⟩
  · exact fun i => (Classical.choose_spec (ex i (p i))).1
  · intro x hx
    rw [hf] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i+1, (Classical.choose_spec (ex i (p i))).2⟩

end Stages
/-- Data read from the first-letter block of the inserted copy.
The old divisors are exactly the prefixes of some coefficient. -/
structure Inserted (birth : A → I) (a b m : A) (n : ℕ → A) : Prop where
  above : a < b
  old_a : birth a < birth m
  old_b : birth b < birth m
  attached : m ≤ b
  terms : ∀ i, n i ≤ a ∧ n i ≤ m
  divisors : ∀ ⦃t⦄, birth t < birth m → t ≤ m → ∃ i, t ≤ n i
  block : ∃ B : Set A, m ∈ B ∧
    (∀ ⦃x y⦄, x ≤ y → birth x = birth m → birth y = birth m → (x ∈ B ↔ y ∈ B)) ∧
    ∀ ⦃x t⦄, x ∈ B → birth t < birth m → x ≤ t → b ≤ t

namespace Inserted

variable {a b m : A} {n : ℕ → A} (P : Inserted birth a b m n)

include P

theorem gate : Gate birth m b := by
  obtain ⟨_, hm, _, exit⟩ := P.block
  exact ⟨P.old_b, P.attached, fun _ ho h => exit hm ho h⟩

theorem outside : ¬ m ≤ a :=
  fun h => P.above.not_ge (P.gate.least P.old_a h)

variable (D : Stages birth loop)

include D

/-- At its birth, every new divisor of the old arrow lies in a
different first-letter block from the inserted copy. -/
theorem first_join {z : A} (hz : z ≤ a) (he : birth z = birth m) :
    Joins z m b := by
  refine ⟨hz.trans P.above.le, P.attached, ?_⟩
  intro w hzw hmw
  obtain ⟨y, j, hy⟩ := D.joins hzw hmw
  rw [he, max_self] at hy
  rcases hy.eq_or_lt with e | lt
  · obtain ⟨_, hm, block, exit⟩ := P.block
    have h := (block j.left he e).mpr ((block j.right rfl e).mp hm)
    exact (P.above.not_ge (exit h P.old_a hz)).elim
  · exact (P.gate.least lt j.right).trans (j.least hzw hmw)

/-- The profile holds for *all* divisors in the union, including those
first created at later stages. -/
theorem profile [WellFoundedLT I] {z : A} (hz : z ≤ a) :
    (∃ i, z ≤ n i) ∨ Joins z m b := by
  induction hi : birth z using WellFoundedLT.induction generalizing z with
  | ind i ih =>
    rcases lt_trichotomy (birth z) (birth m) with old | same | new
    · by_cases hm : z ≤ m
      · exact Or.inl (P.divisors old hm)
      exact Or.inr ⟨hz.trans P.above.le, P.attached,
        fun _ hzw hmw => D.gate_le P.gate old hm hmw hzw⟩
    · exact Or.inr (P.first_join D hz same)
    · have ha := P.old_a.trans new
      obtain ⟨g, _, hg, _⟩ := D.exit hz ha
      rcases ih (birth g) (hi ▸ hg.old) (hg.least ha hz) rfl with ⟨j, hj⟩ | j
      · exact Or.inl ⟨j, hg.extends_word.trans hj⟩
      · exact Or.inr ⟨hz.trans P.above.le, P.attached, fun _ hzw hmw =>
          j.least (D.gate_le hg new (fun h => P.outside (h.trans hz)) hzw hmw) hmw⟩

theorem exact_prefixes [WellFoundedLT I] {z : A} :
    (z ≤ m ∧ z ≤ a) ↔ ∃ i, z ≤ n i := by
  constructor
  · rintro ⟨hm, ha⟩
    rcases P.profile D ha with h | j
    · exact h
    · exact (P.old_b.ne (congrArg birth (le_antisymm (j.least hm le_rfl) P.attached))).elim
  · rintro ⟨i, hi⟩
    exact ⟨hi.trans (P.terms i).2, hi.trans (P.terms i).1⟩

theorem other_join {m' : A} {n' : ℕ → A} (Q : Inserted birth a b m' n')
    (age : birth m < birth m') : Joins m m' b := by
  have hn : ¬m ≤ m' := by
    intro h
    obtain ⟨i, hi⟩ := Q.divisors age h
    exact P.outside (hi.trans (Q.terms i).1)
  exact ⟨P.attached, Q.attached, fun _ h h' => D.gate_le Q.gate age hn h' h⟩

end Inserted

universe w

/-- The first-letter calculation and repeated insertions suffice for the ideal
form of the copying assertion. Here `J` indexes repetitions. The relation
`fixes` can be instantiated by `m b = b` in the category. -/
theorem Stages.copies [WellFoundedLT I] {J : Type w}
    (D : Stages birth loop) {a b e : A} {U : Set A} (fixes : A → Prop)
    (he : e ∈ U) (directed : DirectedOn (· ≤ ·) U) (lower : IsLowerSet U)
    (bounded : ∀ x ∈ U, x ≤ a) (loops : ∀ x ∈ U, loop x)
    (supply : ∀ n : ℕ → A, n 0 = e → Monotone n → (∀ i, n i ≤ a) → (∀ i, loop (n i)) →
      ∃ m : J → A, Function.Injective (birth ∘ m) ∧
        ∀ i, loop (m i) ∧ fixes (m i) ∧ Inserted birth a b (m i) n) :
    ∃ m : J → A, Function.Injective m ∧
      (∀ i, loop (m i) ∧ fixes (m i) ∧
        {x | x ≤ m i} ∩ {x | x ≤ a} = U ∧
        ∀ z, z ≤ a → z ∉ U → Joins z (m i) b) ∧
      ∀ i j, i ≠ j → Joins (m i) (m j) b := by
  obtain ⟨n, hn, mono, hmem, cof⟩ := D.cofinal_sequence he directed bounded loops
  obtain ⟨m, inj, data⟩ := supply n hn mono (fun i => bounded _ (hmem i))
    (fun i => loops _ (hmem i))
  refine ⟨m, fun _ _ h => inj (congrArg birth h), ?_, ?_⟩
  · intro i
    obtain ⟨hl, hf, P⟩ := data i
    refine ⟨hl, hf, Set.ext ?_, ?_⟩
    · intro x
      exact (P.exact_prefixes D).trans ⟨fun ⟨j, hj⟩ => lower hj (hmem j), cof x⟩
    · intro z hz hnz
      rcases P.profile D hz with ⟨j, hj⟩ | h
      · exact (hnz (lower hj (hmem j))).elim
      · exact h
  · intro i j hij
    have ne : birth (m i) ≠ birth (m j) := inj.ne hij
    have p := (data i).2.2
    have q := (data j).2.2
    rcases lt_or_gt_of_ne ne with h | h
    · exact p.other_join D q h
    · exact (q.other_join D p h).symm

end Halving.Diagrams
