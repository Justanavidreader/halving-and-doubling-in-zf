/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
New arrows receive a stage stamp while old arrows retain their insertion laws. -/

import Halving.DiagramsRegular

/-!
# Attaching a successor extension to a marked chain

Only new arrows receive the current stamp. The first-letter rule and
the strict exit bound need to be checked on those new arrows. For arrows
that already existed the corresponding statements follow by restriction.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I] {i : I} {A : Chart I} {h k r : ℕ}

/-- Unmarked data used to extend a chart. -/
structure Layer (A : Chart I) where
  C : Levels.{0}
  inc : Extension A.C C
  codes : ∀ h k, Nonempty (C.Hom h k ↪ (ℕ → ℕ))
  joins : C.HasJoins
  thin : C.Thin

namespace Layer

variable (L : Layer A)

def Old (x : L.C.Arrow h) : Prop := ∃ y, L.inc.pos y = x

/-- Local conditions for a single extension, without reference to the
ages of its old arrows. -/
structure Rules (L : Layer A) : Prop where
  block : ∀ ⦃h⦄ ⦃x y : L.C.Arrow h⦄, ¬ L.Old x → ¬ L.Old y → x ≤ y →
    ∀ u, L.inc.pos u ≤ y → L.inc.pos u ≤ x
  exit : ∀ ⦃h⦄ ⦃x : L.C.Arrow h⦄ ⦃t : A.C.Arrow h⦄, ¬ L.Old x → x ≤ L.inc.pos t →
    ∃ g m : A.C.Arrow h, (∀ u, x ≤ L.inc.pos u ↔ g ≤ u) ∧
      g.dst < m.dst ∧ m ≤ g ∧ ∀ u, L.inc.pos u ≤ x → u ≤ m
  fresh : ∃ h k, ∃ y : L.C.Hom h k, ¬ ∃ x, L.inc.map x = y

noncomputable section

open Classical in
def label (i : I) (y : L.C.Hom h k) : Slot I :=
  if hy : ∃ x, L.inc.map x = y then A.slot (choose hy)
  else (some i, (choice (L.codes h k)) y)

theorem label_old (i : I) (x : A.C.Hom h k) : L.label i (L.inc.map x) = A.slot x := by
  have ex : ∃ v, L.inc.map v = L.inc.map x := ⟨x, rfl⟩
  rw [label, dite_eq_left ex, L.inc.inj (Classical.choose_spec ex)]

theorem label_new (i : I) {y : L.C.Hom h k} (hy : ¬ ∃ x, L.inc.map x = y) :
    L.label i y = (some i, (Classical.choice (L.codes h k)) y) := by
  rw [label, dite_eq_right hy]

theorem age_cases (i : I) (y : L.C.Hom h k) :
    (∃ x, L.inc.map x = y) ∨ (L.label i y).1 = some i := by
  by_cases he : ∃ x, L.inc.map x = y
  · exact Or.inl he
  · exact Or.inr (congrArg Prod.fst (L.label_new i he))

theorem label_inj (before : Before i A) : Function.Injective (L.label (h := h) (k := k) i) := by
  intro y z e
  by_cases hy : ∃ x, L.inc.map x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [L.label_old] at e
    rcases L.age_cases i z with ⟨w, rfl⟩ | hn
    · rw [L.label_old] at e
      exact congrArg L.inc.map (A.inj e)
    · exact ((before x).ne ((congrArg Prod.fst e).trans hn)).elim
  · rw [L.label_new i hy] at e
    by_cases hz : ∃ x, L.inc.map x = z
    · obtain ⟨x, rfl⟩ := hz
      rw [L.label_old] at e
      exact ((before x).ne (congrArg Prod.fst e.symm)).elim
    · rw [L.label_new i hz] at e
      exact (Classical.choice (L.codes h k)).injective (congrArg Prod.snd e)

def attach (before : Before i A) : Chart I where
  C := L.C
  slot := L.label i
  inj := fun h => L.label_inj before h
  joins := L.joins
  drops k := ⟨L.inc.map (Classical.choice (A.drops k))⟩

variable (before : Before i A)

def inclusion : Inclusion A (L.attach before) where
  toExtension := L.inc
  slots := L.label_old i
  covers x y h := (L.age_cases i y).resolve_right fun hn =>
    (before x).not_ge ((show (i : WithBot I) = (L.attach before).age y from hn.symm).trans_le h)

theorem le_attach : A ≤ L.attach before := ⟨L.inclusion before⟩

theorem embedding : emb (L.le_attach before) = L.inc :=
  emb_eq _ (L.inclusion before)

theorem after (R : L.Rules) : After i (L.attach before) := by
  constructor
  · intro h k y
    rcases L.age_cases i y with ⟨x, rfl⟩ | hy
    · exact ((congrArg Prod.fst (L.label_old i x)) :
        (L.attach before).age _ = A.age x).trans_le (before x).le
    · exact (show (L.attach before).age y = i from hy).le
  · obtain ⟨h, k, y, hy⟩ := R.fresh
    exact ⟨h, k, y, congrArg Prod.fst (L.label_new i hy)⟩

theorem old_birth (x : A.C.Arrow h) :
    (L.attach before).birth (L.inc.pos x) = A.birth x :=
  congrArg Prod.fst (L.label_old i x.val)

theorem new_birth {x : L.C.Arrow h} (nx : ¬ L.Old x) :
    (L.attach before).birth x = i := by
  have hn : ¬ ∃ u, L.inc.map u = x.val := by
    rintro ⟨v, hv⟩
    exact nx ⟨Arrow.mk x.dst v, congrArg (Arrow.mk x.dst) hv⟩
  exact congrArg Prod.fst (L.label_new i hn)

theorem old_iff (x : L.C.Arrow h) :
    L.Old x ↔ (L.attach before).birth x < i := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [L.old_birth]
    exact before v.val
  · intro hx
    by_contra hn
    exact hx.ne (L.new_birth before hn)

theorem attach_joins (R : L.Rules) (reg : A.Regular) {x y w : L.C.Arrow h}
    (hx : x ≤ w) (hy : y ≤ w) :
    ∃ z, Joins x y z ∧ (L.attach before).birth z ≤
      max ((L.attach before).birth x) ((L.attach before).birth y) := by
  have maxBirth (z : L.C.Arrow h) : (L.attach before).birth z ≤ i :=
    (L.after before R).1 z.val
  by_cases ox : L.Old x
  · by_cases oy : L.Old y
    · obtain ⟨u, rfl⟩ := ox
      obtain ⟨v, rfl⟩ := oy
      have h := lift_joins (L.le_attach before) reg (x := u) (y := v) (w := w)
      rw [L.embedding before] at h
      exact h hx hy
    · obtain ⟨z, j⟩ := L.joins _ _ _ hx hy
      exact ⟨z, j, le_max_iff.mpr (Or.inr ((maxBirth z).trans_eq (L.new_birth before oy).symm))⟩
  · obtain ⟨z, j⟩ := L.joins _ _ _ hx hy
    exact ⟨z, j, le_max_iff.mpr (Or.inl ((maxBirth z).trans_eq (L.new_birth before ox).symm))⟩

theorem attach_block (R : L.Rules) (reg : A.Regular) (x : L.C.Arrow h) :
    (L.attach before).Block x := by
  by_cases ox : L.Old x
  · obtain ⟨u, rfl⟩ := ox
    rw [← L.embedding before]
    exact lift_block (L.le_attach before) reg u
  intro z t hx hz ht htz
  rw [L.new_birth before ox] at hz ht
  obtain ⟨u, rfl⟩ := (L.old_iff before t).mpr ht
  have nz : ¬ L.Old z := fun ho => ((L.old_iff before z).mp ho).ne hz
  exact R.block ox nz hx u htz

theorem attach_exit (R : L.Rules) (reg : A.Regular) (x : L.C.Arrow h) :
    (L.attach before).Exit x := by
  by_cases ox : L.Old x
  · obtain ⟨u, rfl⟩ := ox
    rw [← L.embedding before]
    exact lift_exit (L.le_attach before) reg u
  intro y hx hy
  rw [L.new_birth before ox] at hy
  obtain ⟨v, rfl⟩ := (L.old_iff before y).mpr hy
  obtain ⟨g, m, hg, hl, hmg, hm⟩ := R.exit ox hx
  have old (u : A.C.Arrow h) :
      (L.attach before).birth (L.inc.pos u) < (L.attach before).birth x := by
    rw [L.old_birth, L.new_birth before ox]
    exact before u.val
  refine ⟨L.inc.pos g, L.inc.pos m, ⟨old g, (hg g).mpr le_rfl, ?_⟩,
    hl, old m, L.inc.pos_le.mpr hmg, ?_⟩
  · intro t ht hxt
    rw [L.new_birth before ox] at ht
    obtain ⟨u, rfl⟩ := (L.old_iff before t).mpr ht
    exact L.inc.pos_le.mpr ((hg u).mp hxt)
  · intro t ht htx
    rw [L.new_birth before ox] at ht
    obtain ⟨u, rfl⟩ := (L.old_iff before t).mpr ht
    exact L.inc.pos_le.mpr (hm u htx)

theorem regular (R : L.Rules) (reg : A.Regular) :
    (L.attach before).Regular where
  thin := L.thin
  joins := fun _ _ _ _ hx hy => L.attach_joins before R reg hx hy
  same_head := fun _ x => L.attach_block before R reg x
  exit := fun _ x => L.attach_exit before R reg x

end
end Layer
end Halving.Diagrams.Levels.Chart
