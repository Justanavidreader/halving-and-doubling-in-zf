/- Paper reference: Halving-and-doubling.latex, Appendix A.2, (10).
The first letter determines the old divisors and the possible exits to an old cone. -/

import Halving.DiagramsWords

/-!
# The cones in a strict insertion

Old divisors of a new arrow depend on its first letter. We calculate the
old part of every cone by recursion on the word, and show that conditional
joins exist and all old intersections are preserved.
-/

namespace Halving.Diagrams

universe u

theorem Joins.of_le {A : Type u} [PartialOrder A] {x y : A} (h : x ≤ y) :
    Joins x y y := ⟨h, le_rfl, fun _ _ hy => hy⟩

namespace Levels

variable (C : Levels.{u}) {h i j k l H : ℕ}

/-- Every pair of positions with a common continuation has a join. -/
def HasJoins : Prop :=
  ∀ ⦃h⦄ (x y w : C.Arrow h), x ≤ w → y ≤ w → ∃ z, Joins x y z

/-- Prefix a whole position by a fixed arrow. -/
def front (u : C.Hom h i) (x : C.Arrow i) : C.Arrow h := ⟨x.dst, C.mul u x.val⟩

theorem front_le_iff (u : C.Hom h i) {x y : C.Arrow i} :
    C.front u x ≤ C.front u y ↔ x ≤ y := by
  constructor
  · rintro ⟨v, hv⟩
    change C.mul (C.mul u x.val) v = C.mul u y.val at hv
    exact ⟨v, C.cancel u ((C.assoc u x.val v).symm.trans hv)⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (C.assoc u x.val v).trans (congrArg (C.mul u) hv)⟩

theorem le_front (u : C.Hom h i) (x : C.Arrow i) :
    Arrow.mk i u ≤ C.front u x := ⟨x.val, rfl⟩

theorem front_of_le {u : C.Hom h i} {w : C.Arrow h}
    (huw : Arrow.mk i u ≤ w) : ∃ x, C.front u x = w := by
  obtain ⟨v, hv⟩ := huw
  exact ⟨Arrow.mk w.dst v, congrArg (Arrow.mk w.dst) hv⟩

theorem front_joins (u : C.Hom h i) {x y z : C.Arrow i} (hz : Joins x y z) :
    Joins (C.front u x) (C.front u y) (C.front u z) := by
  refine ⟨(C.front_le_iff u).mpr hz.left, (C.front_le_iff u).mpr hz.right, ?_⟩
  intro w hx hy
  obtain ⟨v, rfl⟩ := C.front_of_le ((C.le_front u x).trans hx)
  exact (C.front_le_iff u).mpr
    (hz.least ((C.front_le_iff u).mp hx) ((C.front_le_iff u).mp hy))

namespace Path

noncomputable section

variable {C} {a : C.Hom H (k + 1)} (P : Path a) (e : C.Hom (k + 1) k)

/-- An old position in the extension. -/
def IsOld (x : (P.expanded e).Arrow h) : Prop := ∃ u, x = P.includeOld e u

/-- Membership in a first-letter block. -/
def Head (x : (P.expanded e).Arrow h) (s : P.Letter h) : Prop :=
  ∃ y : P.Raw H x.dst, x.val.val = Raw.cons s y

def depth (x : (P.expanded e).Arrow h) : ℕ := x.val.val.length

/-- A single letter as an arrow in the new category. -/
def single (s : P.Letter h) : (P.expanded e).Hom h H :=
  ⟨Raw.cons s (Raw.old (C.one H)), True.intro, by
    rintro ⟨u, _⟩
    exact (lt_of_lt_of_le (Nat.lt_succ_self k) (C.down a)).not_ge (C.down u)⟩

def push (s : P.Letter h) (y : (P.expanded e).Arrow H) :=
  (P.expanded e).front (P.single e s) y

theorem push_val (s : P.Letter h) (y : (P.expanded e).Arrow H) :
    (P.push e s y).val.val = Raw.prepend e s y.val.val := by
  change Raw.prepend e s (Raw.oldAct (C.one H) y.val.val) = _
  rw [Raw.oldAct_one]

theorem push_le_iff (s : P.Letter h) {x y : (P.expanded e).Arrow H} :
    P.push e s x ≤ P.push e s y ↔ x ≤ y :=
  (P.expanded e).front_le_iff _

theorem push_exit (s : P.Letter h) (u : C.Arrow k) :
    P.push e s (P.includeOld e (C.front (C.mul a e) u)) =
      P.includeOld e (C.front (P.exit e s) u) := by
  apply congrArg (Arrow.mk u.dst)
  apply Subtype.ext
  exact (P.push_val e s (P.includeOld e (C.front (C.mul a e) u))).trans
    (Raw.prepend_exit e s u.val)

theorem decompose (x : (P.expanded e).Arrow h) :
    P.IsOld e x ∨ ∃ (s : P.Letter h) (y : (P.expanded e).Arrow H),
      P.Head e x s ∧ x = P.push e s y ∧ P.depth e x = P.depth e y + 1 := by
  rcases x with ⟨j, ⟨w, hw⟩⟩
  cases w with
  | old u => exact Or.inl ⟨Arrow.mk j u, rfl⟩
  | cons s v =>
    change v.reduced e ∧ ¬v.redex e at hw
    let y : (P.expanded e).Arrow H := ⟨j, ⟨v, hw.1⟩⟩
    refine Or.inr ⟨s, y, ⟨v, rfl⟩, ?_, rfl⟩
    apply congrArg (Arrow.mk j)
    apply Subtype.ext
    exact ((P.push_val e s y).trans (Raw.prepend_keep e s hw.2)).symm

theorem head_unique {x : (P.expanded e).Arrow h} {s t : P.Letter h}
    (hs : P.Head e x s) (ht : P.Head e x t) : s = t := by
  obtain ⟨_, es⟩ := hs
  obtain ⟨_, et⟩ := ht
  exact (Raw.cons.inj (es.symm.trans et)).1

theorem head_new {x : (P.expanded e).Arrow h} {s : P.Letter h}
    (hs : P.Head e x s) : ¬ P.IsOld e x := by
  rintro ⟨u, rfl⟩
  obtain ⟨_, he⟩ := hs
  cases he

theorem head_divisors {x : (P.expanded e).Arrow h} {s : P.Letter h}
    (hs : P.Head e x s) (u : C.Arrow h) :
    P.includeOld e u ≤ x ↔ u ∈ P.divisors s := by
  obtain ⟨y, hy⟩ := hs
  constructor
  · rintro ⟨⟨w, _⟩, hw⟩
    have h : Raw.oldAct u.val w = Raw.cons s y := (congrArg Subtype.val hw).trans hy
    cases w with
    | old _ => cases h
    | cons t _ => exact ⟨t, (Raw.cons.inj h).1⟩
  · rintro ⟨t, ht⟩
    have hw : (Raw.cons s y).reduced e := hy ▸ x.val.property
    refine ⟨⟨Raw.cons t y, hw⟩, Subtype.ext ?_⟩
    exact (congrArg (fun r => Raw.cons r y) ht).trans hy.symm

/-- A right extension either stays in its block or exits through the
specified strict drop. -/
theorem head_extension {x w : (P.expanded e).Arrow h} {s : P.Letter h}
    (hs : P.Head e x s) (hxw : x ≤ w) :
    P.Head e w s ∨ ∃ u : C.Arrow k, w = P.includeOld e (C.front (P.exit e s) u) := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨v, hv⟩ := hxw
  have h : Raw.mul e (Raw.cons s y) v.val = w.val.val :=
    (congrArg (fun z => Raw.mul e z v.val) hy.symm).trans (congrArg Subtype.val hv)
  rcases Raw.head_cases e s y v.val with ht | ⟨u, _, hu⟩
  · exact Or.inl ⟨Raw.mul e y v.val, h.symm.trans ht⟩
  · exact Or.inr ⟨Arrow.mk w.dst u,
      congrArg (Arrow.mk w.dst) (Subtype.ext (h.symm.trans hu))⟩

/-- Old divisors cannot change as long as the extension is new. -/
theorem keeps_divisors {x w : (P.expanded e).Arrow h} (nx : ¬ P.IsOld e x)
    (nw : ¬ P.IsOld e w) (hxw : x ≤ w) (u : C.Arrow h) :
    P.includeOld e u ≤ w ↔ P.includeOld e u ≤ x := by
  obtain ⟨s, _, hs, _⟩ := (P.decompose e x).resolve_left nx
  rcases P.head_extension e hs hxw with hw | ⟨v, hv⟩
  · exact (P.head_divisors e hw u).trans (P.head_divisors e hs u).symm
  · exact (nw ⟨_, hv⟩).elim

/-- If two old cones overlap at a new point, they overlap at an old point
which is a prefix of the new one. This proves preservation of disjointness. -/
theorem old_intersection {x y : C.Arrow h} {w : (P.expanded e).Arrow h}
    (hx : P.includeOld e x ≤ w) (hy : P.includeOld e y ≤ w) :
    ∃ z : C.Arrow h, x ≤ z ∧ y ≤ z ∧ P.includeOld e z ≤ w := by
  rcases P.decompose e w with ⟨z,rfl⟩ | ⟨s, _, hs, _⟩
  · exact ⟨z, (P.old_le_iff e).mp hx, (P.old_le_iff e).mp hy, le_rfl⟩
  · obtain ⟨z, hz, h₁, h₂⟩ := P.divisors_directed s x ((P.head_divisors e hs x).mp hx)
      y ((P.head_divisors e hs y).mp hy)
    exact ⟨z, h₁, h₂, (P.head_divisors e hs z).mpr hz⟩

theorem old_joins {x y z : C.Arrow h} (j : Joins x y z) :
    Joins (P.includeOld e x) (P.includeOld e y) (P.includeOld e z) := by
  refine ⟨(P.old_le_iff e).mpr j.left, (P.old_le_iff e).mpr j.right, ?_⟩
  intro w hx hy
  obtain ⟨t, ht, hu, hw⟩ := P.old_intersection e hx hy
  exact ((P.old_le_iff e).mpr (j.least ht hu)).trans hw

/-- Exact computation of old continuations after prepending one letter. -/
theorem push_old_iff (s : P.Letter h) (y : (P.expanded e).Arrow H) (t : C.Arrow h) :
    P.push e s y ≤ P.includeOld e t ↔
      ∃ u : C.Arrow k, y ≤ P.includeOld e (C.front (C.mul a e) u) ∧
        C.front (P.exit e s) u = t := by
  constructor
  · intro hle
    obtain ⟨z, hz⟩ := (P.expanded e).front_of_le
      (((P.expanded e).le_front (P.single e s) y).trans hle)
    change P.push e s z = P.includeOld e t at hz
    rw [← hz, P.push_le_iff] at hle
    rcases z with ⟨r, ⟨v, hv⟩⟩
    rcases t with ⟨d, t⟩
    have hd : r = d := congrArg Arrow.dst hz
    subst d
    let z : (P.expanded e).Arrow H := ⟨r, ⟨v, hv⟩⟩
    have hp : Raw.prepend e s v = Raw.old t := by
      have he := (Arrow.mk.inj hz).2
      exact (P.push_val e s z).symm.trans (congrArg Subtype.val (eq_of_heq he))
    by_cases hred : Raw.redex e v
    · obtain ⟨u, rfl⟩ := hred
      rw [Raw.prepend_exit] at hp
      exact ⟨Arrow.mk r u, hle, congrArg (Arrow.mk r) (Raw.old.inj hp)⟩
    · rw [Raw.prepend_keep e s hred] at hp
      cases hp
  · rintro ⟨u, hy, rfl⟩
    rw [← P.push_exit, P.push_le_iff]
    exact hy

/-- A least old extension determines the whole old part of the cone. -/
def OldGate (x : (P.expanded e).Arrow h) (g : C.Arrow h) : Prop :=
  ∀ t, x ≤ P.includeOld e t ↔ g ≤ t

/-- The gate of a suffix computes the gate of the whole word by a
single old intersection with the b-cone. -/
theorem push_gate {s : P.Letter h} {y : (P.expanded e).Arrow H} {g : C.Arrow H}
    (gy : P.OldGate e y g) {u : C.Arrow k}
    (hu : Joins g (Arrow.mk k (C.mul a e)) (C.front (C.mul a e) u)) :
    P.OldGate e (P.push e s y) (C.front (P.exit e s) u) := by
  intro t
  constructor
  · intro ht
    obtain ⟨v, hv, rfl⟩ := (P.push_old_iff e s y t).mp ht
    have hle := hu.least ((gy _).mp hv) (C.le_front (C.mul a e) v)
    exact (C.front_le_iff _).mpr ((C.front_le_iff _).mp hle)
  · intro ht
    have h := (P.push_old_iff e s y (C.front (P.exit e s) u)).mpr
      ⟨u, (gy _).mpr hu.left, rfl⟩
    exact h.trans ((P.old_le_iff e).mpr ht)

variable (oldJoins : C.HasJoins)

include oldJoins

/-- Every word admitting an old extension admits a least one. -/
theorem gate_exists {x : (P.expanded e).Arrow h} {t : C.Arrow h}
    (hle : x ≤ P.includeOld e t) : ∃ g, P.OldGate e x g := by
  induction hd : P.depth e x using Nat.strong_induction_on generalizing h x t with
  | ind n ih =>
    rcases P.decompose e x with ⟨z, rfl⟩ | ⟨s, y, _, rfl, hy⟩
    · exact ⟨z, fun _ => P.old_le_iff e⟩
    obtain ⟨u, hu, _⟩ := (P.push_old_iff e s y t).mp hle
    obtain ⟨g, hg⟩ := ih (P.depth e y)
      (lt_of_lt_of_eq (Nat.lt_succ_self _) (hy.symm.trans hd)) hu rfl
    obtain ⟨v, hv⟩ := oldJoins _ _ _ ((hg _).mp hu) (C.le_front (C.mul a e) u)
    obtain ⟨w, rfl⟩ := C.front_of_le hv.right
    exact ⟨_, P.push_gate e hg hv⟩

/-- The old divisors of a new word are bounded strictly below its gate.
The gate ends at a lower level than the source. -/
theorem strict_gate {x : (P.expanded e).Arrow h} {t : C.Arrow h}
    (nx : ¬ P.IsOld e x) (hle : x ≤ P.includeOld e t) :
    ∃ g m : C.Arrow h, P.OldGate e x g ∧ g.dst < h ∧ m < g ∧
      ∀ u, P.includeOld e u ≤ x → u ≤ m := by
  obtain ⟨g, hg⟩ := P.gate_exists e oldJoins hle
  obtain ⟨s, y, hs, he, _⟩ := (P.decompose e x).resolve_left nx
  have hxg := (hg g).mpr le_rfl
  rw [he] at hxg
  obtain ⟨v, _, rfl⟩ := (P.push_old_iff e s y g).mp hxg
  exact ⟨_, Arrow.mk (k+1) (P.margin s), hg,
    lt_of_le_of_lt (C.down v.val) (P.exit_not_loop s),
    (P.margin_lt_exit e s).trans_le (C.le_front _ v),
    fun u hu => P.divisors_bound s ((P.head_divisors e hs u).mp hu)⟩

omit oldJoins in
/-- Every extension of the old gate is old, since its target is below H. -/
theorem above_gate_old {x w : (P.expanded e).Arrow h} {g : C.Arrow h}
    (nx : ¬ P.IsOld e x) (hg : P.OldGate e x g) (hw : P.includeOld e g ≤ w) :
    P.IsOld e w := by
  obtain ⟨s, y, _, rfl, _⟩ := (P.decompose e x).resolve_left nx
  obtain ⟨v, _, rfl⟩ := (P.push_old_iff e s y g).mp ((hg g).mpr le_rfl)
  obtain ⟨z, hz⟩ := hw
  have hl : v.dst < H := lt_of_le_of_lt (C.down v.val)
    (lt_of_lt_of_le (Nat.lt_succ_self k) (C.down a))
  obtain ⟨u, hu⟩ := Raw.low hl z.val
  have he : z = P.old e u := Subtype.ext hu
  rw [he] at hz
  exact ⟨Arrow.mk w.dst (C.mul (C.mul (P.exit e s) v.val) u),
    congrArg (Arrow.mk w.dst) hz.symm⟩

/-- When a common extension has to be old, intersect the two old gates. -/
theorem join_via_gates {x y w : (P.expanded e).Arrow h} (hx : x ≤ w) (hy : y ≤ w)
    (all_old : ∀ z, x ≤ z → y ≤ z → P.IsOld e z) :
    ∃ z, Joins x y z := by
  obtain ⟨t, rfl⟩ := all_old w hx hy
  obtain ⟨g, hg⟩ := P.gate_exists e oldJoins hx
  obtain ⟨f, hf⟩ := P.gate_exists e oldJoins hy
  obtain ⟨v, hv⟩ := oldJoins _ _ t ((hg t).mp hx) ((hf t).mp hy)
  refine ⟨P.includeOld e v, (hg v).mpr hv.left, (hf v).mpr hv.right, ?_⟩
  intro z h₁ h₂
  obtain ⟨u, rfl⟩ := all_old z h₁ h₂
  exact (P.old_le_iff e).mpr (hv.least ((hg u).mp h₁) ((hf u).mp h₂))

theorem join_old_new (u : C.Arrow h) {x w : (P.expanded e).Arrow h}
    (hn : ¬P.IsOld e x) (hu : P.includeOld e u ≤ w) (hx : x ≤ w) :
    ∃ z, Joins (P.includeOld e u) x z := by
  by_cases hux : P.includeOld e u ≤ x
  · exact ⟨_, Joins.of_le hux⟩
  refine P.join_via_gates e oldJoins hu hx ?_
  intro z huz hxz
  by_contra h
  exact hux ((P.keeps_divisors e hn h hxz u).mp huz)

/-- The full conditional join calculation. Equal heads cancel. Distinct
heads force every common extension through the old part of both cones. -/
theorem expanded_joins : (P.expanded e).HasJoins := by
  intro h x y w hx hy
  induction hd : P.depth e x using Nat.strong_induction_on generalizing h x y w with
  | ind n ih =>
    by_cases ox : P.IsOld e x
    · obtain ⟨u, rfl⟩ := ox
      by_cases oy : P.IsOld e y
      · obtain ⟨v, rfl⟩ := oy
        obtain ⟨t, hu, hv, _⟩ := P.old_intersection e hx hy
        obtain ⟨_, j⟩ := oldJoins _ _ _ hu hv
        exact ⟨_, P.old_joins e j⟩
      · exact P.join_old_new e oldJoins _ oy hx hy
    by_cases oy : P.IsOld e y
    · obtain ⟨v, rfl⟩ := oy
      obtain ⟨_, j⟩ := P.join_old_new e oldJoins _ ox hy hx
      exact ⟨_, j.symm⟩
    obtain ⟨s, X, hs, rfl, hX⟩ := (P.decompose e x).resolve_left ox
    obtain ⟨t, Y, ht, rfl, _⟩ := (P.decompose e y).resolve_left oy
    by_cases hst : s = t
    · subst t
      obtain ⟨W, rfl⟩ := (P.expanded e).front_of_le
        (((P.expanded e).le_front (P.single e s) X).trans hx)
      obtain ⟨_, j⟩ := ih (P.depth e X)
        (lt_of_lt_of_eq (Nat.lt_succ_self _) (hX.symm.trans hd))
        X Y W ((P.push_le_iff e s).mp hx) ((P.push_le_iff e s).mp hy) rfl
      exact ⟨_, (P.expanded e).front_joins _ j⟩
    · refine P.join_via_gates e oldJoins hx hy ?_
      intro z hxz hyz
      rcases P.head_extension e hs hxz with gs | ⟨_, hz⟩
      · rcases P.head_extension e ht hyz with gt | ⟨_, hz⟩
        · exact (hst (P.head_unique e gs gt)).elim
        · exact ⟨_, hz⟩
      · exact ⟨_, hz⟩

end
end Path
end Levels
end Halving.Diagrams
