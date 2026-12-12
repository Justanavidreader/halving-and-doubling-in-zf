/- Paper reference: Halving-and-doubling.latex, Appendix A.2, (11).
One insertion realizes the required pattern of intersections. -/

import Halving.DiagramsCones

/-!
# Applying the countable-stage and copying arguments to a strict insertion

The birth function on a single extension has values 0 and 1. The old
arrows have birth 0. We verify all the local hypotheses used in the
transfinite argument, and derive the exact copying profile at this stage.
-/

namespace Halving.Diagrams.Levels

universe u

variable (C : Levels.{u}) {h i j k H : ℕ}

theorem arrow_countable (h : ℕ) (hc : ∀ i, Countable (C.Hom h i)) :
    Countable (C.Arrow h) := by
  let _ : ∀ i, Countable (C.Hom h i) := hc
  let f : (Σ i, C.Hom h i) → C.Arrow h := fun x => ⟨x.1, x.2⟩
  exact Function.Surjective.countable (f := f) (fun y => ⟨⟨y.dst, y.val⟩, rfl⟩)

theorem loop_prefix {x y : C.Arrow h} (hxy : x ≤ y) (hy : y.dst = h) : x.dst = h := by
  obtain ⟨u, _⟩ := hxy
  exact le_antisymm (C.down x.val) (hy.symm.trans_le (C.down u))

namespace Path

noncomputable section

variable {C} {a : C.Hom H (k + 1)} (P : Path a) (e : C.Hom (k + 1) k)

open Classical in
def birth (x : (P.expanded e).Arrow h) : ℕ := if P.IsOld e x then 0 else 1

theorem birth_old (u : C.Arrow h) : P.birth e (P.includeOld e u) = 0 := by
  rw [birth, ite_eq_left (show P.IsOld e (P.includeOld e u) from ⟨u, rfl⟩)]

theorem birth_new {x : (P.expanded e).Arrow h} (nx : ¬ P.IsOld e x) :
    P.birth e x = 1 := by rw [birth, ite_eq_right nx]

theorem birth_bound (x : (P.expanded e).Arrow h) : P.birth e x ≤ 1 := by
  unfold birth
  split
  · exact Nat.le_succ 0
  · exact le_rfl

theorem birth_lt {x y : (P.expanded e).Arrow h} :
    P.birth e x < P.birth e y ↔ P.IsOld e x ∧ ¬ P.IsOld e y := by
  constructor
  · intro hxy
    constructor
    · by_contra nx
      rw [P.birth_new e nx] at hxy
      exact hxy.not_ge (P.birth_bound e y)
    · rintro ⟨u, rfl⟩
      rw [P.birth_old e] at hxy
      exact Nat.not_lt_zero _ hxy
  · rintro ⟨⟨u, rfl⟩, ny⟩
    rw [P.birth_old e, P.birth_new e ny]
    exact Nat.zero_lt_succ 0

theorem stage_joins (joins : C.HasJoins) {x y w : (P.expanded e).Arrow h}
    (hx : x ≤ w) (hy : y ≤ w) :
    ∃ z, Joins x y z ∧ P.birth e z ≤ max (P.birth e x) (P.birth e y) := by
  by_cases ox : P.IsOld e x
  · by_cases oy : P.IsOld e y
    · obtain ⟨u, rfl⟩ := ox
      obtain ⟨v, rfl⟩ := oy
      obtain ⟨_, hu, hv, _⟩ := P.old_intersection e hx hy
      obtain ⟨_, hj⟩ := joins _ _ _ hu hv
      exact ⟨_, P.old_joins e hj, by rw [P.birth_old]; exact Nat.zero_le _⟩
    · obtain ⟨z, hj⟩ := P.expanded_joins e joins x y w hx hy
      exact ⟨z, hj, by rw [P.birth_new e oy]; exact (P.birth_bound e z).trans (le_max_right _ _)⟩
  · obtain ⟨z, hj⟩ := P.expanded_joins e joins x y w hx hy
    exact ⟨z, hj, by rw [P.birth_new e ox]; exact (P.birth_bound e z).trans (le_max_left _ _)⟩

/-- A strict insertion on a countable category satisfies all five local
hypotheses of the countability and permanence theorems. -/
theorem stages (h : ℕ) (hc : ∀ i j, Countable (C.Hom i j)) (joins : C.HasJoins) :
    Stages (P.birth e) (fun x : (P.expanded e).Arrow h => x.dst = h) where
  small _ := by
    have _ : ∀ i j, Countable (C.Hom i j) := hc
    have _ := (P.expanded e).arrow_countable h (fun _ => P.expanded_countable e)
    exact Set.countable_univ.mono (Set.subset_univ _)
  loop_prefix := fun _ _ => (P.expanded e).loop_prefix
  joins := fun _ _ _ hx hy => P.stage_joins e joins hx hy
  same_head := by
    intro x z t hx eq ht htz
    obtain ⟨⟨u, rfl⟩, nx⟩ := (P.birth_lt e).mp ht
    have nz := ((P.birth_lt e).mp (ht.trans_eq eq.symm)).2
    exact (P.keeps_divisors e nx nz hx u).mp htz
  exit := by
    intro x y hxy hy
    obtain ⟨⟨u, rfl⟩, nx⟩ := (P.birth_lt e).mp hy
    obtain ⟨g, m, hg, hlow, hlt, hbound⟩ := P.strict_gate e joins nx hxy
    have old (z : C.Arrow h) : P.birth e (P.includeOld e z) < P.birth e x :=
      (P.birth_lt e).mpr ⟨⟨z, rfl⟩, nx⟩
    refine ⟨P.includeOld e g, P.includeOld e m, ⟨old g, (hg g).mpr le_rfl, ?_⟩,
      hlow.ne, old m, lt_of_le_not_ge ((P.old_le_iff e).mpr hlt.le)
        (fun h => hlt.not_ge ((P.old_le_iff e).mp h)), ?_⟩
    · intro t ht hxt
      obtain ⟨z, rfl⟩ := ((P.birth_lt e).mp ht).1
      exact (P.old_le_iff e).mpr ((hg z).mp hxt)
    · intro t ht htx
      obtain ⟨z, rfl⟩ := ((P.birth_lt e).mp ht).1
      exact (P.old_le_iff e).mpr (hbound z htx)

/-- The four positions used to state the profile in the new diagram. -/
def anchor : (P.expanded e).Arrow H := P.includeOld e (Arrow.mk (k+1) a)

def base : (P.expanded e).Arrow H := P.includeOld e (Arrow.mk k (C.mul a e))

def copy : (P.expanded e).Arrow H := Arrow.mk H (P.gen e 0)

def node (i : ℕ) : (P.expanded e).Arrow H := P.includeOld e (Arrow.mk H (P.n i))

theorem copy_head : P.Head e (P.copy e) (P.p 0) := ⟨Raw.old (C.one H), rfl⟩

theorem copy_new : ¬ P.IsOld e (P.copy e) := P.head_new e (P.copy_head e)

theorem same_block {x y : (P.expanded e).Arrow h} (hxy : x ≤ y)
    (nx : ¬ P.IsOld e x) (ny : ¬ P.IsOld e y) (s : P.Letter h) :
    P.Head e x s ↔ P.Head e y s := by
  obtain ⟨t, _, ht, _⟩ := (P.decompose e x).resolve_left nx
  rcases P.head_extension e ht hxy with hy | ⟨_, hold⟩
  · constructor
    · intro hs
      rw [P.head_unique e hs ht]
      exact hy
    · intro hs
      rw [P.head_unique e hs hy]
      exact ht
  · exact (ny ⟨_, hold⟩).elim

theorem copy_block_exit {x t : (P.expanded e).Arrow H} (hx : P.Head e x (P.p 0))
    (ht : P.IsOld e t) (hxt : x ≤ t) : P.base e ≤ t := by
  rcases P.head_extension e hx hxt with h | ⟨u, hu⟩
  · exact (P.head_new e h ht).elim
  · rw [hu, P.p_zero_exit]
    exact (P.old_le_iff e).mpr (C.le_front _ u)

/-- The concrete one-step expansion supplies exactly the local insertion
data required by the permanence argument. -/
theorem inserted :
    Inserted (P.birth e) (P.anchor e) (P.base e) (P.copy e) (P.node e) where
  above := by
    refine lt_of_le_not_ge ((P.old_le_iff e).mpr ⟨e, rfl⟩) ?_
    intro h
    obtain ⟨u, _⟩ := (P.old_le_iff e).mp h
    exact Nat.not_succ_le_self k (C.down u)
  old_a := (P.birth_lt e).mpr ⟨⟨_, rfl⟩, P.copy_new e⟩
  old_b := (P.birth_lt e).mpr ⟨⟨_, rfl⟩, P.copy_new e⟩
  attached := ⟨P.old e (C.mul a e), P.gen_fixes e⟩
  terms i := ⟨(P.old_le_iff e).mpr ⟨P.tail i, P.n_tail i⟩, ⟨P.gen e i, P.gen_factor e i⟩⟩
  divisors := by
    intro t ht htm
    obtain ⟨u, rfl⟩ := ((P.birth_lt e).mp ht).1
    obtain ⟨i, hi⟩ := (P.p_divisors u).mp ((P.head_divisors e (P.copy_head e) u).mp htm)
    exact ⟨i, (P.old_le_iff e).mpr hi⟩
  block := by
    refine ⟨{x | P.Head e x (P.p 0)}, P.copy_head e, ?_, ?_⟩
    · intro x y hxy ex ey
      have nx : ¬P.IsOld e x := by
        rintro ⟨u, rfl⟩
        rw [P.birth_old, P.birth_new e (P.copy_new e)] at ex
        cases ex
      have ny : ¬P.IsOld e y := by
        rintro ⟨u, rfl⟩
        rw [P.birth_old, P.birth_new e (P.copy_new e)] at ey
        cases ey
      exact P.same_block e hxy nx ny _
    · intro x t hx ht hxt
      exact P.copy_block_exit e hx ((P.birth_lt e).mp ht).1 hxt

/-- The exact profile in the extension, for old and new divisors alike. -/
theorem copy_profile (hc : ∀ i j, Countable (C.Hom i j)) (joins : C.HasJoins) :
    (∀ z, z ≤ P.copy e ∧ z ≤ P.anchor e ↔ ∃ i, z ≤ P.node e i) ∧
    ∀ z, z ≤ P.anchor e → ¬ z ≤ P.copy e → Joins z (P.copy e) (P.base e) := by
  have D := P.stages e H hc joins
  have Q := P.inserted e
  refine ⟨fun _ => Q.exact_prefixes D, ?_⟩
  intro z hz hne
  rcases Q.profile D hz with ⟨i, hi⟩ | hj
  · exact (hne (hi.trans (Q.terms i).2)).elim
  · exact hj

end
end Path
end Halving.Diagrams.Levels
