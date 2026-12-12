/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Successor stages realize typed insertion and merger requests. -/

import Halving.DiagramsAttach
import Halving.DiagramsCardinal
import Halving.DiagramsScheduleRun

/-!
# Realization of all scheduled diagram requests

A valid request over a marked stage is realized by the typed word
construction or the merger. Invalid requests and empty mergers use a
harmless insertion, so each successor introduces at least one new arrow.
-/

namespace Halving.Diagrams

/-- The insertion profile only tests ages against the birth of the new
copy. Relabelling earlier stages preserves the profile. -/
theorem Inserted.relabel {X J K : Type} [PartialOrder X] [LinearOrder J] [LinearOrder K]
    {age : X → J} {age' : X → K} {a b m : X} {n : ℕ → X}
    (P : Inserted age a b m n)
    (earlier : ∀ x, age x < age m ↔ age' x < age' m)
    (same : ∀ x, age' x = age' m → age x = age m) : Inserted age' a b m n where
  above := P.above
  old_a := (earlier _).mp P.old_a
  old_b := (earlier _).mp P.old_b
  attached := P.attached
  terms := P.terms
  divisors := fun _ h => P.divisors ((earlier _).mpr h)
  block := by
    obtain ⟨B, hm, block, exit⟩ := P.block
    exact ⟨B, hm, fun _ _ h hx hy => block h (same _ hx) (same _ hy),
      fun _ _ hx ht => exit hx ((earlier _).mpr ht)⟩

namespace Levels.Chart

variable {I : Type} [LinearOrder I] {i : I} {A : Chart I}
    {h H k : ℕ} {a : A.C.Hom H (k+1)} (S : Schedule I)
    (P : Path a) (e : A.C.Hom (k+1) k) (reg : A.Regular)

namespace Layer

noncomputable section

def insertion (A : Chart I) {a : A.C.Hom H (k+1)} (P : Path a) (e : A.C.Hom (k+1) k)
    (reg : A.Regular) : Layer A where
  C := P.expanded e
  inc := P.extension e
  codes := expanded_codes S A P e
  joins := P.expanded_joins e A.joins
  thin := P.expanded_thin e reg.thin

theorem insertion_old (x : (P.expanded e).Arrow h) :
    (insertion S A P e reg).Old x ↔ P.IsOld e x :=
  ⟨fun ⟨y, he⟩ => ⟨y, he.symm⟩, fun ⟨y, he⟩ => ⟨y, he.symm⟩⟩

theorem insertion_rules : (insertion S A P e reg).Rules where
  block := by
    intro h x y nx ny hxy u hu
    exact (P.keeps_divisors e (fun h => nx ((insertion_old S P e reg _).mpr h))
      (fun h => ny ((insertion_old S P e reg _).mpr h)) hxy u).mp hu
  exit := by
    intro h x t nx hx
    have fresh : ¬P.IsOld e x := fun h => nx ((insertion_old S P e reg _).mpr h)
    obtain ⟨g, hg⟩ := P.gate_exists e A.joins (x := x) (t := t) hx
    obtain ⟨s, y, hs, he, _⟩ := (P.decompose e x).resolve_left fresh
    have hxg := (hg g).mpr le_rfl
    rw [he] at hxg
    obtain ⟨v, _, rfl⟩ := (P.push_old_iff e s y g).mp hxg
    exact ⟨_, Arrow.mk (k+1) (P.margin s), hg, Nat.lt_succ_of_le (A.C.down v.val),
      (P.margin_lt_exit e s).le.trans (A.C.le_front _ v),
      fun u hu => P.divisors_bound s ((P.head_divisors e hs u).mp hu)⟩
  fresh := by
    refine ⟨H, H, P.gen e 0, ?_⟩
    rintro ⟨u, hu⟩
    exact P.copy_new e ⟨Arrow.mk H u, congrArg (Arrow.mk H) hu.symm⟩

theorem insertion_profile (before : Before i A) :
    Inserted ((insertion S A P e reg).attach before).birth
      (P.anchor e) (P.base e) (P.copy e) (P.node e) := by
  let L := insertion S A P e reg
  have fresh : ¬ L.Old (P.copy e) :=
    fun ho => P.copy_new e ((insertion_old S P e reg _).mp ho)
  have eq (x : (P.expanded e).Arrow H) :
      P.birth e x < P.birth e (P.copy e) ↔
      (L.attach before).birth x < (L.attach before).birth (P.copy e) := by
    rw [P.birth_lt, and_iff_left (P.copy_new e), L.new_birth before fresh]
    exact (insertion_old S P e reg _).symm.trans (L.old_iff before x)
  refine (P.inserted e).relabel eq ?_
  intro x he
  have nx : ¬P.IsOld e x := fun hx => ((eq x).mp ((P.birth_lt e).mpr
    ⟨hx, P.copy_new e⟩)).ne he
  rw [P.birth_new _ nx, P.birth_new _ (P.copy_new e)]

variable {n : ℕ} {q : Fin n → ℕ} (D : A.C.Plan q) (high : ∀ i, q i < H)

def merger (A : Chart I) (D : A.C.Plan q) (high : ∀ i, q i < H)
    (reg : A.Regular) : Layer A where
  C := D.merged high
  inc := D.extension high
  codes := merged_codes S A D high
  joins := D.merged_joins high A.joins
  thin := D.merged_thin high reg.thin

theorem merge_new {i} (z : A.C.Hom h H) (s : D.Spot i) :
    ¬ (merger S A D high reg).Old (D.fresh high z s) := by
  rintro ⟨⟨j, x⟩, he⟩
  have hij : j = i := congrArg Arrow.dst he
  subst j
  have h : Plan.Form.old x = Plan.Form.fresh z s := eq_of_heq (Arrow.mk.inj he).2
  cases h

theorem merger_rules (ne : Nonempty (Fin n)) : (merger S A D high reg).Rules where
  block := by
    rintro h ⟨i, x⟩ y nx _ hxy u hu
    cases x with
    | old x => exact (nx ⟨Arrow.mk i x, rfl⟩).elim
    | fresh z s =>
      have le := (D.old_le high u y).mp hu
      rw [D.fresh_shadow high (x := z) (s := s) hxy] at le
      exact (D.old_le high u (D.fresh high z s)).mpr le
  exit := by
    rintro h ⟨i, x⟩ t nx hx
    cases x with
    | old x => exact (nx ⟨Arrow.mk i x, rfl⟩).elim
    | fresh z s =>
      obtain ⟨_, he⟩ := D.fresh_extension high (x := z) (s := s)
        (w := D.includeOld high t) hx
      cases he
  fresh := by
    obtain ⟨i⟩ := ne
    refine ⟨H, q i, D.link high i, ?_⟩
    rintro ⟨x, hx⟩
    cases hx

end
end Layer
def Counted (A : Chart I) : Prop := ∀ h k, Countable (A.C.Hom h k)

theorem Layer.insertion_counted (before : Before i A) (small : A.Counted) :
    ((Layer.insertion S A P e reg).attach before).Counted := by
  intro h k
  have _ : ∀ h k, Countable (A.C.Hom h k) := small
  exact P.expanded_countable e

theorem Layer.merger_counted {n : ℕ} {q : Fin n → ℕ}
    (D : A.C.Plan q) (high : ∀ i, q i < H) (before : Before i A) (small : A.Counted) :
    ((Layer.merger S A D high reg).attach before).Counted :=
  fun _ _ => D.merged_countable high small

include S

theorem realize_controlled (i : I) (c : Command I) (A : Chart I)
    (before : Before i A) (reg : A.Regular) :
    ∃ B, A ≤ B ∧ After i B ∧ B.Regular ∧ (A.Counted → B.Counted) ∧ Hit c A B := by
  classical
  by_cases hp : c.insert = true ∧ ∃ a e P, ReadPath c A a e P
  · obtain ⟨ins, a, e, P, read⟩ := hp
    let L := Layer.insertion S A P e reg
    have R := Layer.insertion_rules S P e reg
    refine ⟨L.attach before, L.le_attach before, L.after before R, L.regular before R reg,
      Layer.insertion_counted S P e reg before, L.le_attach before, ?_, fun h => by rw [ins] at h; cases h⟩
    intro _ a' e' P' read'
    obtain ⟨rfl, rfl, he⟩ := read.unique read'
    have hP := eq_of_heq he
    subst P'
    rw [L.embedding before]
    refine ⟨P.gen e 0, ?_, P.gen_fixes e, Layer.insertion_profile S P e reg before⟩
    rintro ⟨u, hu⟩
    exact P.copy_new e ⟨Arrow.mk c.h u, congrArg (Arrow.mk c.h) hu.symm⟩
  by_cases hm : c.insert = false ∧ Nonempty (Fin c.k) ∧
      (∀ j, row c j < c.h) ∧ ∃ D, ReadMerge c A D
  · obtain ⟨merge, ne, high, D, read⟩ := hm
    let L := Layer.merger S A D high reg
    have R := Layer.merger_rules S reg D high ne
    refine ⟨L.attach before, L.le_attach before, L.after before R, L.regular before R reg,
      Layer.merger_counted S reg D high before, L.le_attach before, (fun h => by rw [merge] at h; cases h), ?_⟩
    intro _ D' _ read'
    have hD := read.unique read'
    subst D'
    rw [L.embedding before]
    refine ⟨D.link high, ?_, ?_, ?_⟩
    · rintro j ⟨x, hx⟩
      cases hx
    · intro j l y
      change D.Form c.h (row c j) l at y
      cases y with
      | old u => exact ⟨u, rfl⟩
      | fresh u _ => exact ((high j).not_ge (A.C.down u)).elim
    · intro j k l x y
      exact D.links_exact high
  · let one := A.C.one 1
    let P : Path (C := A.C) (H := 1) (k := 0) one :=
      ⟨fun _ => one, rfl, fun _ _ _ => ⟨one, A.C.one_mul one⟩, fun _ => ⟨one, A.C.one_mul one⟩⟩
    let e := Classical.choice (A.drops 0)
    let L := Layer.insertion S A P e reg
    have R := Layer.insertion_rules S P e reg
    refine ⟨L.attach before, L.le_attach before, L.after before R, L.regular before R reg,
      Layer.insertion_counted S P e reg before, L.le_attach before, ?_, ?_⟩
    · exact fun ins a e P read => (hp ⟨ins, a, e, P, read⟩).elim
    · intro merge D high read
      have empty : ∀ j : Fin c.k, False := fun j => hm ⟨merge, ⟨j⟩, high, D, read⟩
      exact ⟨fun j => (empty j).elim, fun j => (empty j).elim,
        fun j => (empty j).elim, fun j => (empty j).elim⟩

theorem realize_step (i : I) (c : Command I) (A : Chart I)
    (before : Before i A) (reg : A.Regular) :
    ∃ B, A ≤ B ∧ After i B ∧ B.Regular ∧ Hit c A B := by
  obtain ⟨B, le, after, ok, _, hit⟩ := realize_controlled S i c A before reg
  exact ⟨B, le, after, ok, hit⟩

/-- An actual chain performing all requests, with no size hypothesis on
its proper stages. -/
theorem exists_recurrent [WellFoundedLT I] :
    ∃ D : Chart I, D.Regular ∧ D.Recurrent := by
  have _ : Nonempty I := ⟨S.codes.symm (fun _ => 0)⟩
  exact recurrent_of_steps S regular_limit regular_sup (realize_step S)

end Levels.Chart
end Halving.Diagrams
