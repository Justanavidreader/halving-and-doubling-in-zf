/- Paper reference: Halving-and-doubling.latex, §7.
This auxiliary condition-level pairing uses countable closure and finite parity to pair
occupied codes. -/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Hom.Basic
import Mathlib.Order.WellFounded

/-!
# Pairing occupied codes over a countably closed forcing

A fixed well-order of ordered code pairs controls two choices. A greedy recursion
first assigns edges whose endpoints cannot be assigned by an earlier edge below
the current condition. At most one occupied code can then have no possible edge.
Below a condition certifying such a code, finite parity and countable closure
provide a sequence of edges into which that code can be inserted.
-/

namespace Halving.BooleanPairing

universe u v w

variable {P : Type u} [Preorder P] {C : Type v}

/-- Stronger conditions preserve occupancy. -/
def OccupancyMonotone (occ : P → C → Prop) : Prop :=
  ∀ ⦃p q x⦄, q ≤ p → occ p x → occ q x

/-- Every descending sequence of conditions has a common strengthening. -/
def CountablyClosed (P : Type u) [Preorder P] : Prop :=
  ∀ s : ℕ → P, (∀ n, s (n + 1) ≤ s n) → ∃ q, ∀ n, q ≤ s n

/-- A finite set that gives exactly the occupied codes on a whole cone has even size. -/
def FiniteEven (occ : P → C → Prop) : Prop :=
  ∀ (p : P) (s : Finset C), (∀ x ∈ s, occ p x) →
    (∀ q ≤ p, ∀ x, occ q x → x ∈ s) → Even s.card

private def End (a : C × C) (x : C) : Prop := x = a.1 ∨ x = a.2

private def Meet (a b : C × C) : Prop := ∃ x, End a x ∧ End b x

private def Possible (F : P → Prop) (p : P) : Prop := ∃ q ≤ p, F q

private theorem possible_of_le {F : P → Prop} {p q : P} (hq : q ≤ p)
    (h : Possible F q) : Possible F p := by
  obtain ⟨s, hs, hsF⟩ := h
  exact ⟨s, hs.trans hq, hsF⟩

private theorem possible_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {F : P → Prop} {F' : P' → Prop} (h : ∀ q, F q ↔ F' (e q)) (p : P) :
    Possible F p ↔ Possible F' (e p) := by
  constructor
  · rintro ⟨q, hq, hF⟩
    exact ⟨e q, e.monotone hq, (h q).mp hF⟩
  · rintro ⟨q, hq, hF⟩
    refine ⟨e.symm q, ?_, (h (e.symm q)).mpr ?_⟩
    · simpa using e.symm.monotone hq
    · simpa using hF

variable (r : (C × C) → (C × C) → Prop) [IsWellOrder (C × C) r]
    (occ : P → C → Prop)

private def base : (C × C) → P → Prop :=
  (IsWellOrder.wf (r := r)).fix (C := fun _ => P → Prop)
    fun a earlier p => a.1 ≠ a.2 ∧ occ p a.1 ∧ occ p a.2 ∧
      ∀ b (hb : r b a), Meet a b → ¬ Possible (earlier b hb) p

private theorem base_iff (a : C × C) (p : P) :
    base r occ a p ↔ a.1 ≠ a.2 ∧ occ p a.1 ∧ occ p a.2 ∧
      ∀ b, r b a → Meet a b → ¬ Possible (base r occ b) p := by
  unfold base
  rw [WellFounded.fix_eq]

private theorem base_ends {a : C × C} {p : P} (ha : base r occ a p) :
    a.1 ≠ a.2 ∧ occ p a.1 ∧ occ p a.2 :=
  let h := (base_iff r occ a p).mp ha
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem base_occupied {a : C × C} {p : P} {x : C} (ha : base r occ a p)
    (hx : End a x) : occ p x := by
  rcases hx with hx | hx
  · exact hx.symm ▸ (base_ends r occ ha).2.1
  · exact hx.symm ▸ (base_ends r occ ha).2.2

private theorem base_mono (hocc : OccupancyMonotone occ) {a : C × C} {p q : P}
    (hq : q ≤ p) (ha : base r occ a p) : base r occ a q := by
  obtain ⟨hne, h₁, h₂, hearlier⟩ := (base_iff r occ a p).mp ha
  exact (base_iff r occ a q).mpr
    ⟨hne, hocc hq h₁, hocc hq h₂, fun b hb hm hp => hearlier b hb hm (possible_of_le hq hp)⟩

private theorem base_unique {a b : C × C} {p : P} (ha : base r occ a p)
    (hb : base r occ b p) (hm : Meet a b) : a = b := by
  rcases trichotomous_of r a b with h | h | h
  · obtain ⟨x, hx, hy⟩ := hm
    exact ((base_iff r occ b p).mp hb).2.2.2 a h ⟨x, hy, hx⟩ ⟨p, le_rfl, ha⟩ |>.elim
  · exact h
  · exact ((base_iff r occ a p).mp ha).2.2.2 b h hm ⟨p, le_rfl, hb⟩ |>.elim

private theorem base_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {occ' : P' → C → Prop} (h : ∀ p x, occ p x ↔ occ' (e p) x) :
    ∀ a p, base r occ a p ↔ base r occ' a (e p) := by
  intro a
  induction a using (IsWellOrder.wf (r := r)).induction with
  | h a ih =>
    intro p
    rw [base_iff r occ a p, base_iff r occ' a (e p), h p a.1, h p a.2]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun b => forall_congr' fun hb => ?_
    exact imp_congr_right fun _ => not_congr (possible_transport e (ih b hb) p)

private def HasBaseEdge (p : P) (x : C) : Prop :=
  ∃ a, base r occ a p ∧ End a x

/-- An orphan is occupied at this condition and has no possible preliminary edge. -/
private def Orphan (p : P) (x : C) : Prop :=
  occ p x ∧ ¬ Possible (fun q => HasBaseEdge r occ q x) p

private theorem orphan_mono (hocc : OccupancyMonotone occ) {p q : P} {x : C}
    (hq : q ≤ p) (hx : Orphan r occ p x) : Orphan r occ q x :=
  ⟨hocc hq hx.1, fun h => hx.2 (possible_of_le hq h)⟩

private theorem orphan_unique {p : P} {x y : C} (hx : Orphan r occ p x)
    (hy : Orphan r occ p y) : x = y := by
  by_contra hne
  apply hx.2
  refine ⟨p, le_rfl, (x, y), (base_iff r occ (x, y) p).mpr ⟨hne, hx.1, hy.1, ?_⟩, Or.inl rfl⟩
  rintro b _ ⟨z, hz, hz'⟩ ⟨q, hq, hb⟩
  rcases hz with he | he
  · exact hx.2 ⟨q, hq, b, hb, by simpa only [he] using hz'⟩
  · exact hy.2 ⟨q, hq, b, hb, by simpa only [he] using hz'⟩

private theorem orphan_not_end {p : P} {x : C} {a : C × C}
    (hx : Orphan r occ p x) (ha : base r occ a p) : ¬ End a x :=
  fun he => hx.2 ⟨p, le_rfl, a, ha, he⟩

private theorem orphan_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {occ' : P' → C → Prop} (h : ∀ p x, occ p x ↔ occ' (e p) x) (p : P) (x : C) :
    Orphan r occ p x ↔ Orphan r occ' (e p) x := by
  unfold Orphan
  refine and_congr (h p x) (not_congr (possible_transport e (fun q => ?_) p))
  unfold HasBaseEdge
  simp only [base_transport r occ e h]

private noncomputable def endpoints (s : Finset (C × C)) : Finset C := by
  classical
  exact s.biUnion fun a => {a.1, a.2}

private theorem mem_endpoints {s : Finset (C × C)} {x : C} :
    x ∈ endpoints s ↔ ∃ a ∈ s, End a x := by
  classical
  simp [endpoints, End]

private theorem card_endpoints {p : P} (s : Finset (C × C))
    (hs : ∀ a ∈ s, base r occ a p) : (endpoints s).card = 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [endpoints]
  | @insert a s ha ih =>
    have hbase := hs a (Finset.mem_insert_self _ _)
    have hs' : ∀ b ∈ s, base r occ b p := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hnew {z : C} (hz : End a z) : z ∉ endpoints s := by
      intro hz'
      obtain ⟨b, hb, hz'⟩ := mem_endpoints.mp hz'
      have hab := base_unique r occ hbase (hs' b hb) ⟨z, hz, hz'⟩
      exact ha (hab ▸ hb)
    have h₁ : a.1 ∉ insert a.2 (endpoints s) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(base_ends r occ hbase).1, hnew (Or.inl rfl)⟩
    have h₂ : a.2 ∉ endpoints s := hnew (Or.inr rfl)
    have hins : endpoints (insert a s) = insert a.1 (insert a.2 (endpoints s)) := by
      simp [endpoints, Finset.biUnion_insert, Finset.insert_union]
    rw [hins, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_insert_of_notMem ha, ih hs']
    omega

/-- Below an orphan, a finite supply of preliminary edges can always be extended.
Otherwise its endpoints together with the orphan certify an odd occupied set. -/
private theorem new_edge (hocc : OccupancyMonotone occ) (heven : FiniteEven occ)
    {p : P} {x : C} (hx : Orphan r occ p x) (s : Finset (C × C))
    (hs : ∀ a ∈ s, base r occ a p) : ∃ a ∉ s, Possible (base r occ a) p := by
  classical
  by_contra h
  let F := insert x (endpoints s)
  have hnot : x ∉ endpoints s := by
    intro hx'
    obtain ⟨a, ha, hxa⟩ := mem_endpoints.mp hx'
    exact orphan_not_end r occ hx (hs a ha) hxa
  have hcard : F.card = 2 * s.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, card_endpoints r occ s hs]
  have he : Even F.card := heven p F (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx.1
    · obtain ⟨a, ha, hya⟩ := mem_endpoints.mp hy
      exact base_occupied r occ (hs a ha) hya) (by
    intro q hq y hy
    by_contra hyn
    have hyx : y ≠ x := fun heq => hyn (Finset.mem_insert.mpr (Or.inl heq))
    have hy' : Orphan r occ q y := by
      refine ⟨hy, ?_⟩
      rintro ⟨d, hd, a, ha, hya⟩
      have has : a ∈ s := by
        by_contra hn
        exact h ⟨a, hn, d, hd.trans hq, ha⟩
      exact hyn (Finset.mem_insert_of_mem (mem_endpoints.mpr ⟨a, has, hya⟩))
    exact hyx (orphan_unique r occ hy' (orphan_mono r occ hocc hq hx)))
  obtain ⟨n, hn⟩ := he
  rw [hcard] at hn
  omega

private def FirstAt (p : P) (S : Set (C × C)) (a : C × C) : Prop :=
  a ∉ S ∧ base r occ a p ∧ ∀ b, r b a → b ∉ S → ¬ Possible (base r occ b) p

private theorem first_mono (hocc : OccupancyMonotone occ) {p q : P} {S : Set (C × C)}
    {a : C × C} (hq : q ≤ p) (ha : FirstAt r occ p S a) : FirstAt r occ q S a :=
  ⟨ha.1, base_mono r occ hocc hq ha.2.1,
    fun b hb hS hp => ha.2.2 b hb hS (possible_of_le hq hp)⟩

private theorem first_unique {p : P} {S : Set (C × C)} {a b : C × C}
    (ha : FirstAt r occ p S a) (hb : FirstAt r occ p S b) : a = b := by
  rcases trichotomous_of r a b with h | h | h
  · exact (hb.2.2 a h ha.1 ⟨p, le_rfl, ha.2.1⟩).elim
  · exact h
  · exact (ha.2.2 b h hb.1 ⟨p, le_rfl, hb.2.1⟩).elim

private theorem first_exists (hocc : OccupancyMonotone occ) (heven : FiniteEven occ)
    {p : P} {x : C} (hx : Orphan r occ p x) (s : Finset (C × C))
    (hs : ∀ a ∈ s, base r occ a p) :
    ∃ q ≤ p, ∃ a, FirstAt r occ q (s : Set (C × C)) a := by
  let A : Set (C × C) := {a | a ∉ s ∧ Possible (base r occ a) p}
  have hA : A.Nonempty := new_edge r occ hocc heven hx s hs
  let wf := IsWellOrder.wf (r := r)
  let a := wf.min A hA
  have ha : a ∉ s ∧ Possible (base r occ a) p := wf.min_mem A hA
  obtain ⟨q, hq, hbase⟩ := ha.2
  refine ⟨q, hq, a, ha.1, hbase, ?_⟩
  intro b hba hb hb'
  exact wf.not_lt_min A ⟨hb, possible_of_le hq hb'⟩ hba

private theorem first_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {occ' : P' → C → Prop} (h : ∀ p x, occ p x ↔ occ' (e p) x) (p : P)
    (S : Set (C × C)) (a : C × C) :
    FirstAt r occ p S a ↔ FirstAt r occ' (e p) S a := by
  unfold FirstAt
  simp only [base_transport r occ e h a p]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b => ?_
  exact imp_congr_right fun _ => imp_congr_right fun _ =>
    not_congr (possible_transport e (base_transport r occ e h b) p)

private def Earlier (a : ℕ → C × C) (n : ℕ) : Set (C × C) :=
  {b | ∃ i < n, a i = b}

private def Reserve (p : P) (a : ℕ → C × C) : Prop :=
  ∀ n, FirstAt r occ p (Earlier a n) (a n)

private theorem reserve_mono (hocc : OccupancyMonotone occ) {a : ℕ → C × C} {p q : P}
    (hq : q ≤ p) (ha : Reserve r occ p a) : Reserve r occ q a :=
  fun n => first_mono r occ hocc hq (ha n)

private theorem reserve_base {p : P} {a : ℕ → C × C} (ha : Reserve r occ p a) (n : ℕ) :
    base r occ (a n) p := (ha n).2.1

private theorem reserve_injective {p : P} {a : ℕ → C × C} (ha : Reserve r occ p a) :
    Function.Injective a := by
  intro n m h
  rcases lt_trichotomy n m with hm | hm | hm
  · exact ((ha m).1 ⟨n, hm, h⟩).elim
  · exact hm
  · exact ((ha n).1 ⟨m, hm, h.symm⟩).elim

private theorem reserve_unique {p : P} {a b : ℕ → C × C} (ha : Reserve r occ p a)
    (hb : Reserve r occ p b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hS : Earlier a n = Earlier b n := by
      ext z
      simp only [Earlier, Set.mem_ofPred_eq]
      exact exists_congr fun i => and_congr_right fun hi => by rw [ih i hi]
    have h' := ha n
    rw [hS] at h'
    exact first_unique r occ h' (hb n)

private theorem reserve_exists (hocc : OccupancyMonotone occ) (heven : FiniteEven occ)
    (hclosed : CountablyClosed P) {p : P} {x : C} (hx : Orphan r occ p x) :
    ∃ q ≤ p, ∃ a, Reserve r occ q a := by
  classical
  let State := {t : P × Finset (C × C) //
    Orphan r occ t.1 x ∧ ∀ a ∈ t.2, base r occ a t.1}
  have step (t : State) : ∃ u : State, ∃ a : C × C, u.1.1 ≤ t.1.1 ∧
      u.1.2 = insert a t.1.2 ∧ FirstAt r occ u.1.1 (t.1.2 : Set (C × C)) a := by
    obtain ⟨q, hq, a, ha⟩ := first_exists r occ hocc heven t.2.1 t.1.2 t.2.2
    have hbase (b : C × C) (hb : b ∈ insert a t.1.2) : base r occ b q := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha.2.1
      · exact base_mono r occ hocc hq (t.2.2 b hb)
    exact ⟨⟨(q, insert a t.1.2), orphan_mono r occ hocc hq t.2.1, hbase⟩, a, hq, rfl, ha⟩
  choose next edge hle hset hfirst using step
  let t : ℕ → State :=
    Nat.rec ⟨(p, ∅), hx, fun b hb => (Finset.notMem_empty b hb).elim⟩ (fun _ u => next u)
  let a : ℕ → C × C := fun n => edge (t n)
  have hS (n : ℕ) (b : C × C) : b ∈ (t n).1.2 ↔ b ∈ Earlier a n := by
    induction n with
    | zero => simp [t, Earlier]
    | succ n ih =>
      change b ∈ (next (t n)).1.2 ↔ ∃ i < n + 1, a i = b
      rw [hset, Finset.mem_insert, ih]
      constructor
      · rintro (hb | ⟨i, hi, hb⟩)
        · exact ⟨n, Nat.lt_succ_self n, hb.symm⟩
        · exact ⟨i, hi.trans (Nat.lt_succ_self n), hb⟩
      · rintro ⟨i, hi, hb⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with hi | rfl
        · exact Or.inr ⟨i, hi, hb⟩
        · exact Or.inl hb.symm
  obtain ⟨q, hq⟩ := hclosed (fun n => (t n).1.1) (fun n => hle (t n))
  refine ⟨q, hq 0, a, fun n => ?_⟩
  rw [← Set.ext (hS n)]
  exact first_mono r occ hocc (hq (n + 1)) (hfirst (t n))

private theorem reserve_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {occ' : P' → C → Prop} (h : ∀ p x, occ p x ↔ occ' (e p) x) (p : P) (a : ℕ → C × C) :
    Reserve r occ p a ↔ Reserve r occ' (e p) a := by
  unfold Reserve
  simp only [first_transport r occ e h p]

private def left (x : C) (a : ℕ → C × C) : ℕ → C
  | 0 => x
  | n + 1 => (a n).2

private def Spliced (x : C) (a : ℕ → C × C) (b : C × C) : Prop :=
  ∃ n, b = (left x a n, (a n).1)

private theorem left_injective {p : P} {x : C} {a : ℕ → C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) : Function.Injective (left x a) := by
  intro n m h
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (orphan_not_end r occ hx (reserve_base r occ ha m) (Or.inr h)).elim
  | succ n =>
    cases m with
    | zero => exact (orphan_not_end r occ hx (reserve_base r occ ha n) (Or.inr h.symm)).elim
    | succ m =>
      have he := base_unique r occ (reserve_base r occ ha n) (reserve_base r occ ha m)
        ⟨(a n).2, Or.inr rfl, Or.inr h⟩
      exact congrArg Nat.succ (reserve_injective r occ ha he)

private theorem right_injective {p : P} {a : ℕ → C × C} (ha : Reserve r occ p a) :
    Function.Injective (fun n => (a n).1) := by
  intro n m h
  exact reserve_injective r occ ha (base_unique r occ (reserve_base r occ ha n)
    (reserve_base r occ ha m) ⟨(a n).1, Or.inl rfl, Or.inl h⟩)

private theorem left_ne_right {p : P} {x : C} {a : ℕ → C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (n m : ℕ) : left x a n ≠ (a m).1 := by
  intro h
  cases n with
  | zero => exact orphan_not_end r occ hx (reserve_base r occ ha m) (Or.inl h)
  | succ n =>
    have he := base_unique r occ (reserve_base r occ ha n) (reserve_base r occ ha m)
      ⟨(a n).2, Or.inr rfl, Or.inl h⟩
    exact (base_ends r occ (reserve_base r occ ha n)).1 (he ▸ h).symm

private theorem left_occupied {p : P} {x : C} {a : ℕ → C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (n : ℕ) : occ p (left x a n) := by
  cases n with
  | zero => exact hx.1
  | succ n => exact (base_ends r occ (reserve_base r occ ha n)).2.2

/-- Insert the orphan before the first reserved edge, then pair the second
end of each reserved edge with the first end of the next. -/
private def RepairedAt (p : P) (x : C) (a : ℕ → C × C) (b : C × C) : Prop :=
  Spliced x a b ∨ (base r occ b p ∧ b ∉ Set.range a)

private theorem repaired_ends {p : P} {x : C} {a : ℕ → C × C} {b : C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (hb : RepairedAt r occ p x a b) :
    b.1 ≠ b.2 ∧ occ p b.1 ∧ occ p b.2 := by
  rcases hb with ⟨n, rfl⟩ | ⟨hb, _⟩
  · exact ⟨left_ne_right r occ hx ha n n, left_occupied r occ hx ha n,
      (base_ends r occ (reserve_base r occ ha n)).2.1⟩
  · exact base_ends r occ hb

private theorem spliced_unique {p : P} {x : C} {a : ℕ → C × C} {b c : C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (hb : Spliced x a b)
    (hc : Spliced x a c) (hm : Meet b c) : b = c := by
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨m, rfl⟩ := hc
  obtain ⟨z, hz, hz'⟩ := hm
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · rw [left_injective r occ hx ha (hz.symm.trans hz')]
  · exact (left_ne_right r occ hx ha n m (hz.symm.trans hz')).elim
  · exact (left_ne_right r occ hx ha m n (hz'.symm.trans hz)).elim
  · rw [right_injective r occ ha (hz.symm.trans hz')]

private theorem spliced_disjoint {p : P} {x : C} {a : ℕ → C × C} {b c : C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (hb : Spliced x a b)
    (hc : base r occ c p) (hc' : c ∉ Set.range a) : ¬ Meet b c := by
  obtain ⟨n, rfl⟩ := hb
  rintro ⟨z, hz, hzc⟩
  rcases hz with rfl | rfl
  · cases n with
    | zero => exact orphan_not_end r occ hx hc hzc
    | succ n =>
      exact hc' ⟨n, base_unique r occ (reserve_base r occ ha n) hc
        ⟨(a n).2, Or.inr rfl, hzc⟩⟩
  · exact hc' ⟨n, base_unique r occ (reserve_base r occ ha n) hc
        ⟨(a n).1, Or.inl rfl, hzc⟩⟩

private theorem repaired_unique {p : P} {x : C} {a : ℕ → C × C} {b c : C × C}
    (hx : Orphan r occ p x) (ha : Reserve r occ p a) (hb : RepairedAt r occ p x a b)
    (hc : RepairedAt r occ p x a c) (hm : Meet b c) : b = c := by
  rcases hb with hb | ⟨hb, hb'⟩ <;> rcases hc with hc | ⟨hc, hc'⟩
  · exact spliced_unique r occ hx ha hb hc hm
  · exact (spliced_disjoint r occ hx ha hb hc hc' hm).elim
  · obtain ⟨z, hz, hz'⟩ := hm
    exact (spliced_disjoint r occ hx ha hc hb hb' ⟨z, hz', hz⟩).elim
  · exact base_unique r occ hb hc hm

private theorem repaired_cover {p : P} {x z : C} {a : ℕ → C × C}
    (hx : Orphan r occ p x) (hz : occ p z) :
    Possible (fun q => ∃ b, RepairedAt r occ q x a b ∧ End b z) p := by
  by_cases hzx : z = x
  · exact ⟨p, le_rfl, (x, (a 0).1), Or.inl ⟨0, rfl⟩, Or.inl hzx⟩
  by_cases hza : ∃ n, End (a n) z
  · obtain ⟨n, hn | hn⟩ := hza
    · exact ⟨p, le_rfl, (left x a n, (a n).1), Or.inl ⟨n, rfl⟩, Or.inr hn⟩
    · exact ⟨p, le_rfl, ((a n).2, (a (n + 1)).1), Or.inl ⟨n + 1, rfl⟩, Or.inl hn⟩
  have hbase : Possible (fun q => HasBaseEdge r occ q z) p := by
    by_contra hb
    exact hzx (orphan_unique r occ ⟨hz, hb⟩ hx)
  obtain ⟨q, hq, b, hb, hbz⟩ := hbase
  refine ⟨q, hq, b, Or.inr ⟨hb, ?_⟩, hbz⟩
  rintro ⟨n, rfl⟩
  exact hza ⟨n, hbz⟩

private def NoOrphan (p : P) : Prop := ¬ Possible (fun q => ∃ x, Orphan r occ q x) p

private def Edge (p : P) (b : C × C) : Prop :=
  (NoOrphan r occ p ∧ base r occ b p) ∨
    ∃ x a, Orphan r occ p x ∧ Reserve r occ p a ∧ RepairedAt r occ p x a b

private theorem edge_mono (hocc : OccupancyMonotone occ) {p q : P} {b : C × C}
    (hq : q ≤ p) (hb : Edge r occ p b) : Edge r occ q b := by
  rcases hb with ⟨hno, hb⟩ | ⟨x, a, hx, ha, hb | ⟨hb, hb'⟩⟩
  · exact Or.inl ⟨fun hp => hno (possible_of_le hq hp), base_mono r occ hocc hq hb⟩
  · exact Or.inr ⟨x, a, orphan_mono r occ hocc hq hx, reserve_mono r occ hocc hq ha, Or.inl hb⟩
  · exact Or.inr ⟨x, a, orphan_mono r occ hocc hq hx, reserve_mono r occ hocc hq ha,
      Or.inr ⟨base_mono r occ hocc hq hb, hb'⟩⟩

private theorem edge_ends {p : P} {b : C × C} (hb : Edge r occ p b) :
    b.1 ≠ b.2 ∧ occ p b.1 ∧ occ p b.2 := by
  rcases hb with ⟨_, hb⟩ | ⟨x, a, hx, ha, hb⟩
  · exact base_ends r occ hb
  · exact repaired_ends r occ hx ha hb

private theorem edge_unique {p : P} {b c : C × C} (hb : Edge r occ p b)
    (hc : Edge r occ p c) (hm : Meet b c) : b = c := by
  rcases hb with ⟨hno, hb⟩ | ⟨x, a, hx, ha, hb⟩ <;>
    rcases hc with ⟨hno', hc⟩ | ⟨y, a', hy, ha', hc⟩
  · exact base_unique r occ hb hc hm
  · exact (hno ⟨p, le_rfl, y, hy⟩).elim
  · exact (hno' ⟨p, le_rfl, x, hx⟩).elim
  · rw [← orphan_unique r occ hx hy, ← reserve_unique r occ ha ha'] at hc
    exact repaired_unique r occ hx ha hb hc hm

/-- The matching depends on the fixed order of code pairs and on occupancy.
It is defined uniformly, independently of the closure and parity hypotheses. -/
def rel (p : P) (x y : C) : Prop := Edge r occ p (x, y)

/-- An edge remains present at every stronger condition. -/
theorem rel_mono (hocc : OccupancyMonotone occ) {p q : P} {x y : C}
    (hq : q ≤ p) (h : rel r occ p x y) : rel r occ q x y :=
  edge_mono r occ hocc hq h

/-- Both ends of an edge are occupied. -/
theorem rel_occupied {p : P} {x y : C} (h : rel r occ p x y) : occ p x ∧ occ p y :=
  (edge_ends r occ h).2

/-- There is only one orientation of an edge, and its ends are distinct. -/
theorem rel_asymm {p : P} {x y : C} (h : rel r occ p x y) : ¬ rel r occ p y x := by
  intro h'
  exact (edge_ends r occ h).1 (congrArg Prod.fst (edge_unique r occ h h'
    ⟨x, Or.inl rfl, Or.inr rfl⟩))

/-- Each occupied code has at most one undirected neighbour at every condition. -/
theorem rel_mate_unique {p : P} {x y z : C} (hy : rel r occ p x y ∨ rel r occ p y x)
    (hz : rel r occ p x z ∨ rel r occ p z x) : y = z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact congrArg Prod.snd (edge_unique r occ hy hz ⟨x, Or.inl rfl, Or.inl rfl⟩)
  · have h := edge_unique r occ hy hz ⟨x, Or.inl rfl, Or.inr rfl⟩
    exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  · have h := edge_unique r occ hy hz ⟨x, Or.inr rfl, Or.inl rfl⟩
    exact (congrArg Prod.fst h).trans (congrArg Prod.snd h)
  · exact congrArg Prod.fst (edge_unique r occ hy hz ⟨x, Or.inr rfl, Or.inr rfl⟩)

/-- Every occupied code acquires an edge under some strengthening. -/
theorem rel_dense (hocc : OccupancyMonotone occ) (heven : FiniteEven occ)
    (hclosed : CountablyClosed P) {p : P} {x : C} (hx : occ p x) :
    ∃ q ≤ p, ∃ y, rel r occ q x y ∨ rel r occ q y x := by
  have hex : Possible (fun q => ∃ b, Edge r occ q b ∧ End b x) p := by
    by_cases hno : NoOrphan r occ p
    · have hbase : Possible (fun q => HasBaseEdge r occ q x) p := by
        by_contra h
        exact hno ⟨p, le_rfl, x, hx, h⟩
      obtain ⟨q, hq, b, hb, hbx⟩ := hbase
      exact ⟨q, hq, b, Or.inl ⟨fun h => hno (possible_of_le hq h), hb⟩, hbx⟩
    · have hp : Possible (fun q => ∃ z, Orphan r occ q z) p :=
        Classical.not_not.mp hno
      obtain ⟨q, hqp, z, hz⟩ := hp
      obtain ⟨d, hdq, a, ha⟩ := reserve_exists r occ hocc heven hclosed hz
      have hzd := orphan_mono r occ hocc hdq hz
      have hxd := hocc (hdq.trans hqp) hx
      obtain ⟨s, hsd, b, hb, hbx⟩ := repaired_cover r occ (a := a) hzd hxd
      exact ⟨s, hsd.trans (hdq.trans hqp), b, Or.inr
        ⟨z, a, orphan_mono r occ hocc hsd hzd, reserve_mono r occ hocc hsd ha, hb⟩, hbx⟩
  obtain ⟨q, hq, ⟨y, z⟩, hb, h | h⟩ := hex
  · subst x
    exact ⟨q, hq, z, Or.inl hb⟩
  · subst x
    exact ⟨q, hq, y, Or.inr hb⟩

/-- Transport occupancy and the condition order while keeping the code pairs
and their well-order fixed. The same rule gives the transported edge. -/
theorem rel_transport {P' : Type w} [Preorder P'] (e : P ≃o P')
    {occ' : P' → C → Prop} (h : ∀ p x, occ p x ↔ occ' (e p) x) (p : P) (x y : C) :
    rel r occ p x y ↔ rel r occ' (e p) x y := by
  have hno : NoOrphan r occ p ↔ NoOrphan r occ' (e p) := by
    unfold NoOrphan
    refine not_congr (possible_transport e (fun q => ?_) p)
    simp only [orphan_transport r occ e h]
  simp only [rel, Edge, RepairedAt, hno, base_transport r occ e h,
    orphan_transport r occ e h, reserve_transport r occ e h]

/-- A family of oriented partial matchings that densely covers the occupied codes. -/
structure IsMatching (R : P → C → C → Prop) : Prop where
  mono : ∀ ⦃p q x y⦄, q ≤ p → R p x y → R q x y
  occupied : ∀ ⦃p x y⦄, R p x y → occ p x ∧ occ p y
  asymm : ∀ ⦃p x y⦄, R p x y → ¬ R p y x
  mate_unique : ∀ ⦃p x y z⦄, (R p x y ∨ R p y x) → (R p x z ∨ R p z x) → y = z
  dense : ∀ ⦃p x⦄, occ p x → ∃ q ≤ p, ∃ y, R q x y ∨ R q y x

/-- Monotone occupancy, finite parity and countable closure give a matching
through the uniform rule `rel`. -/
theorem rel_matching (hocc : OccupancyMonotone occ) (heven : FiniteEven occ)
    (hclosed : CountablyClosed P) : IsMatching occ (rel r occ) where
  mono := fun ⦃_ _ _ _⦄ hq h => rel_mono r occ hocc hq h
  occupied := fun ⦃_ _ _⦄ h => rel_occupied r occ h
  asymm := fun ⦃_ _ _⦄ h => rel_asymm r occ h
  mate_unique := fun ⦃_ _ _ _⦄ hy hz => rel_mate_unique r occ hy hz
  dense := fun ⦃_ _⦄ h => rel_dense r occ hocc heven hclosed h

end Halving.BooleanPairing
