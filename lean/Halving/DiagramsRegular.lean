/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Stage laws persist when joins are checked in a common stage. -/

import Halving.DiagramsLimit
import Halving.DiagramsScheduleLimits

/-!
# Preservation of the stage laws

The age of a join can be checked in a stage containing both of its inputs.
The block and gate conditions at x only mention positions up to the birth
of x. These facts let us pass to unions. For a chain without a last term,
countable traces alone do not suffice for thinness. We use the strict
target inequality at the gate and the limit theorem for thin stages.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I] {A B : Chart I} {h : ℕ}

/-- The block rule at one particular position. -/
def Block (A : Chart I) (x : A.C.Arrow h) : Prop :=
  ∀ ⦃z t⦄, x ≤ z → A.birth z = A.birth x → A.birth t < A.birth x → t ≤ z → t ≤ x

/-- The strict exit rule at one particular position. -/
def Exit (A : Chart I) (x : A.C.Arrow h) : Prop :=
  ∀ ⦃y⦄, x ≤ y → A.birth y < A.birth x →
    ∃ g m, Gate A.birth x g ∧ g.dst < m.dst ∧ A.birth m < A.birth x ∧ m ≤ g ∧
      ∀ ⦃t⦄, A.birth t < A.birth x → t ≤ x → t ≤ m

/-- An old pair admitting any common extension has an old join.
A later common extension need not itself be old. -/
theorem lift_joins (hab : A ≤ B) (reg : A.Regular)
    {x y : A.C.Arrow h} {w : B.C.Arrow h}
    (hx : (emb hab).pos x ≤ w) (hy : (emb hab).pos y ≤ w) :
    ∃ z, Joins ((emb hab).pos x) ((emb hab).pos y) z ∧
      B.birth z ≤ max (B.birth ((emb hab).pos x)) (B.birth ((emb hab).pos y)) := by
  obtain ⟨_, hu, hv, _⟩ := (emb hab).overlap x y w hx hy
  obtain ⟨v, j, hj⟩ := reg.joins hu hv
  exact ⟨_, (emb hab).pos_joins j, by rw [birth_emb, birth_emb, birth_emb]; exact hj⟩

theorem lift_block (hab : A ≤ B) (reg : A.Regular) (x : A.C.Arrow h) :
    B.Block ((emb hab).pos x) := by
  intro z t hz he ht htz
  rw [birth_emb] at he ht
  obtain ⟨y, rfl⟩ := cover_pos hab x z he.le
  obtain ⟨u, rfl⟩ := cover_pos hab x t ht.le
  rw [birth_emb] at he ht
  exact (emb hab).pos_le.mpr (reg.same_head ((emb hab).pos_le.mp hz) he ht
    ((emb hab).pos_le.mp htz))

theorem lift_exit (hab : A ≤ B) (reg : A.Regular) (x : A.C.Arrow h) :
    B.Exit ((emb hab).pos x) := by
  intro y hy ho
  rw [birth_emb] at ho
  obtain ⟨v, rfl⟩ := cover_pos hab x y ho.le
  rw [birth_emb] at ho
  obtain ⟨g, m, hg, hl, hm, hmg, bound⟩ := reg.exit ((emb hab).pos_le.mp hy) ho
  refine ⟨(emb hab).pos g, (emb hab).pos m, ⟨?_, (emb hab).pos_le.mpr hg.extends_word,
    ?_⟩, hl, ?_, (emb hab).pos_le.mpr hmg, ?_⟩
  · rw [birth_emb, birth_emb]; exact hg.old
  · intro t ht hxt
    rw [birth_emb] at ht
    obtain ⟨u, rfl⟩ := cover_pos hab x t ht.le
    rw [birth_emb] at ht
    exact (emb hab).pos_le.mpr (hg.least ht ((emb hab).pos_le.mp hxt))
  · rw [birth_emb, birth_emb]; exact hm
  · intro t ht htx
    rw [birth_emb] at ht
    obtain ⟨u, rfl⟩ := cover_pos hab x t ht.le
    rw [birth_emb] at ht
    exact (emb hab).pos_le.mpr (bound ht ((emb hab).pos_le.mp htx))

/-- Transfer a bounded compatible family lying entirely in one old stage. -/
theorem thin_trace (hab : A ≤ B) (reg : A.Regular) (x : A.C.Arrow h)
    (a : B.C.Arrow h) (U : Set (B.C.Arrow h)) (ha : B.birth a ≤ A.birth x)
    (hb : ∀ u ∈ U, u ≤ a) (hs : ∀ u ∈ U, B.birth u ≤ A.birth x) (L : Loops U) :
    U.Countable := by
  obtain ⟨v, rfl⟩ := cover_pos hab x a ha
  let V : Set (A.C.Arrow h) := {z | (emb hab).pos z ∈ U}
  have cv : V.Countable := by
    refine reg.thin v V (fun z hz => (emb hab).pos_le.mp (hb _ hz)) ?_
    intro y hy z hz
    obtain ⟨w, wy, wz, hw⟩ := L _ hy _ hz
    obtain ⟨t, ty, tz, tw⟩ := (emb hab).overlap y z w wy wz
    exact ⟨t, ty, tz, B.C.loop_prefix tw hw⟩
  refine (cv.image (emb hab).pos).mono ?_
  intro u hu
  obtain ⟨y, rfl⟩ := cover_pos hab x u (hs u hu)
  exact ⟨y, hu, rfl⟩

/-- Every position has already appeared in a regular subcategory. -/
def Covered (B : Chart I) : Prop :=
  ∀ ⦃h⦄ (x : B.C.Arrow h), ∃ A : Chart I, ∃ hab : A ≤ B,
    A.Regular ∧ ∃ y, (emb hab).pos y = x

namespace Covered

variable (K : B.Covered)

include K

theorem joins {x y w : B.C.Arrow h} (hx : x ≤ w) (hy : y ≤ w) :
    ∃ z, Joins x y z ∧ B.birth z ≤ max (B.birth x) (B.birth y) := by
  rcases le_total (B.birth x) (B.birth y) with le | le
  · obtain ⟨A, hab, reg, v, rfl⟩ := K y
    rw [birth_emb] at le
    obtain ⟨u, rfl⟩ := cover_pos hab v x le
    exact lift_joins hab reg hx hy
  · obtain ⟨A, hab, reg, u, rfl⟩ := K x
    rw [birth_emb] at le
    obtain ⟨v, rfl⟩ := cover_pos hab u y le
    exact lift_joins hab reg hx hy

theorem block (x : B.C.Arrow h) : B.Block x := by
  obtain ⟨A, hab, reg, u, rfl⟩ := K x
  exact lift_block hab reg u

theorem exit (x : B.C.Arrow h) : B.Exit x := by
  obtain ⟨A, hab, reg, u, rfl⟩ := K x
  exact lift_exit hab reg u

/-- Use just the attained ages as the indexing order. This accommodates
a proper union whose supremum need not have been reached. -/
theorem thin_stages (h : ℕ) :
    ThinStages (fun x : B.C.Arrow h =>
      (⟨B.birth x, x, rfl⟩ : Set.range (B.birth (i := h)))) Arrow.dst h where
  thin := by
    rintro a U ⟨_, x, rfl⟩ ha hb hs L
    obtain ⟨A, hab, reg, y, rfl⟩ := K x
    have had : B.birth a ≤ B.birth ((emb hab).pos y) := ha
    rw [birth_emb] at had
    exact thin_trace hab reg y a U had hb
      (fun u hu => (show B.birth u ≤ B.birth ((emb hab).pos y) from hs u hu).trans_eq
        (birth_emb hab y)) L
  fall := by rintro x y ⟨v, _⟩; exact B.C.down v
  down x := B.C.down x.val
  joins := by
    intro x y w hx hy
    obtain ⟨z, j, hz⟩ := K.joins hx hy
    refine ⟨z, j, ?_⟩
    rcases le_max_iff.mp hz with h₁ | h₂
    · exact le_max_iff.mpr (Or.inl h₁)
    · exact le_max_iff.mpr (Or.inr h₂)
  same_head := by
    intro x z t hx he ht hz
    exact K.block x hx (congrArg Subtype.val he) ht hz
  lower := by
    intro x y hxy ho
    obtain ⟨g, m, hg, hl, hm, hmg, bound⟩ := K.exit x hxy ho
    have hgy := hg.least ho hxy
    have hd : y.dst ≤ g.dst := by obtain ⟨u, _⟩ := hgy; exact B.C.down u
    exact ⟨m, hm, hd.trans_lt hl, hmg.trans hgy, fun _ ht htx => bound ht htx⟩

theorem regular [WellFoundedLT I] : B.Regular where
  thin := by
    intro h a U hb L
    exact (K.thin_stages h).countable_loops hb L
  joins := fun _ _ _ _ hx hy => K.joins hx hy
  same_head := fun _ x => K.block x
  exit := fun _ x => K.exit x

end Covered
namespace Chain

variable {T : Type} [LinearOrder T] [Nonempty T] (L : Chain I T)

theorem limit_covered (ok : ∀ t, (L.stage t).Regular) : L.limit.Covered := by
  intro h x
  obtain ⟨s, u, hu⟩ := L.limit_exhaustive x.val
  exact ⟨_, L.le_limit s, ok s, Arrow.mk x.dst u, congrArg (Arrow.mk x.dst) hu⟩

theorem limit_before {i : I} (ok : ∀ t, Before i (L.stage t)) : Before i L.limit := by
  intro h k x
  obtain ⟨s, u, rfl⟩ := L.limit_exhaustive x
  rw [age_emb]
  exact ok s u

end Chain

/-- The starting category has one arrow for each allowed pair of levels. -/
def initialCat : Levels.{0} where
  Hom i j := PLift (j ≤ i)
  one _ := ⟨le_rfl⟩
  mul x y := ⟨y.down.trans x.down⟩
  one_mul _ := Subsingleton.elim _ _
  mul_one _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  cancel _ _ _ _ := Subsingleton.elim _ _
  down x := x.down
  conical _ _ _ := Subsingleton.elim _ _

theorem initial_prefix {x y : initialCat.Arrow h} (hle : y.dst ≤ x.dst) : x ≤ y :=
  ⟨PLift.up hle, Subsingleton.elim (α := PLift (y.dst ≤ h)) _ _⟩

theorem initial_joins : initialCat.HasJoins := by
  intro h x y _ _ _
  rcases le_total x.dst y.dst with h | h
  · exact ⟨_, (Joins.of_le (initial_prefix h)).symm⟩
  · exact ⟨_, Joins.of_le (initial_prefix h)⟩

def initial (I : Type) [LinearOrder I] : Chart I where
  C := initialCat
  slot _ := (none, fun _ => 0)
  inj := fun _ => Subsingleton.elim (α := PLift (_ ≤ _)) _ _
  joins := initial_joins
  drops _ := ⟨PLift.up (Nat.le_succ _)⟩

theorem initial_regular : (initial I).Regular where
  thin := by
    intro h a U _ _
    have hc := initialCat.arrow_countable h (fun i => inferInstanceAs (Countable (PLift (i ≤ h))))
    have _ : Countable ((initial I).C.Arrow h) := hc
    exact Set.countable_univ.mono (Set.subset_univ _)
  joins := by
    intro h x y w hx hy
    obtain ⟨z, j⟩ := initial_joins x y w hx hy
    exact ⟨z, j, le_max_left (α := WithBot I) ⊥ ⊥⟩
  same_head := fun _ _ _ _ _ _ h => (lt_irrefl _ h).elim
  exit := fun _ _ _ _ h => (lt_irrefl _ h).elim

variable [WellFoundedLT I]

theorem regular_limit (i : I) (g : Set.Iio i → Chart I) (mono : Monotone g)
    (ok : ∀ j, After j.val (g j) ∧ Regular (g j)) :
    ∃ b, (Before i b ∧ Regular b) ∧ ∀ j, g j ≤ b := by
  by_cases hn : Nonempty (Set.Iio i)
  · let L : Chain I (Set.Iio i) := ⟨g, mono⟩
    refine ⟨L.limit, ⟨L.limit_before ?_, (L.limit_covered (fun t => (ok t).2)).regular⟩,
      L.le_limit⟩
    intro t h k x
    exact ((ok t).1.1 x).trans_lt (WithBot.coe_lt_coe.mpr t.property)
  · exact ⟨initial I, ⟨fun _ _ _ => WithBot.bot_lt_coe i, initial_regular⟩,
      fun j => (hn ⟨j⟩).elim⟩

theorem regular_sup [Nonempty I] (g : I → Chart I) (mono : Monotone g)
    (ok : ∀ i, Regular (g i)) : ∃ s, Regular s ∧ ∀ i, g i ≤ s := by
  let L : Chain I I := ⟨g, mono⟩
  exact ⟨L.limit, (L.limit_covered ok).regular, L.le_limit⟩

end Halving.Diagrams.Levels.Chart
