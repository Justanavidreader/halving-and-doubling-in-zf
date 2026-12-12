/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Slots realize a limit category as a union of hom-sets. -/

import Halving.DiagramsChart

/-!
# Unions of chains of marked categories

The hom-sets at a limit are the unions of the sets of slots. Each finite
calculation can be done in any common stage. The slots eliminate the need
to identify representatives by a further quotient.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I T : Type} [LinearOrder I] [LinearOrder T]
    {h i j k r : ℕ}

structure Chain (I T : Type) [LinearOrder I] [LinearOrder T] where
  stage : T → Chart I
  mono : Monotone stage

namespace Chain

variable (L : Chain I T)

def Hom (i j : ℕ) := {s : Slot I // ∃ t, ∃ x : (L.stage t).C.Hom i j, (L.stage t).slot x = s}

def put (t : T) (x : (L.stage t).C.Hom i j) : L.Hom i j := ⟨_, t, x, rfl⟩

theorem put_inj (t : T) : Function.Injective (L.put (i := i) (j := j) t) :=
  fun _ _ he => (L.stage t).inj (congrArg Subtype.val he)

theorem repr (x : L.Hom i j) : ∃ t, ∃ u, L.put t u = x := by
  obtain ⟨t, u, he⟩ := x.property
  exact ⟨t, u, Subtype.ext he⟩

theorem forward {s t : T} (hst : s ≤ t) (x : (L.stage s).C.Hom i j) :
    L.put t ((emb (L.mono hst)).map x) = L.put s x := Subtype.ext (slot_emb _ _)

theorem later (s : T) (x : L.Hom i j) : ∃ t, s ≤ t ∧ ∃ u, L.put t u = x := by
  obtain ⟨r, u, rfl⟩ := L.repr x
  exact ⟨max s r, le_max_left _ _, _, L.forward (le_max_right _ _) u⟩

theorem pair (x : L.Hom h i) (y : L.Hom j k) :
    ∃ t, ∃ u v, L.put t u = x ∧ L.put t v = y := by
  obtain ⟨s, u, rfl⟩ := L.repr x
  obtain ⟨t, hst, v, rfl⟩ := L.later s y
  exact ⟨t, _, v, L.forward hst u, rfl⟩

theorem triple (x : L.Hom h i) (y : L.Hom i j) (z : L.Hom i k) :
    ∃ t, ∃ u v w, L.put t u = x ∧ L.put t v = y ∧ L.put t w = z := by
  obtain ⟨s, u, v, rfl, rfl⟩ := L.pair x y
  obtain ⟨t, hst, w, rfl⟩ := L.later s z
  exact ⟨t, _, _, w, L.forward hst u, L.forward hst v, rfl⟩

variable [Nonempty T]

noncomputable section

def one (i : ℕ) : L.Hom i i :=
  let t := Classical.arbitrary T
  L.put t ((L.stage t).C.one i)

theorem put_one (t : T) (i : ℕ) : L.put t ((L.stage t).C.one i) = L.one i := by
  suffices ∀ s, L.put t ((L.stage t).C.one i) = L.put s ((L.stage s).C.one i) from
    this (Classical.arbitrary T)
  intro s
  obtain ⟨r, ht, hs⟩ := exists_ge_ge t s
  rw [← L.forward ht, ← L.forward hs, Extension.one, Extension.one]

/-- A multiplication result witnessed in one stage. -/
def Product (x : L.Hom h i) (y : L.Hom i j) (z : L.Hom h j) : Prop :=
  ∃ t, ∃ u v, L.put t u = x ∧ L.put t v = y ∧ L.put t ((L.stage t).C.mul u v) = z

omit [Nonempty T] in
theorem product_exists (x : L.Hom h i) (y : L.Hom i j) : ∃ z, L.Product x y z := by
  obtain ⟨t, u, v, rfl, rfl⟩ := L.pair x y
  exact ⟨_, t, u, v, rfl, rfl, rfl⟩

def mul (x : L.Hom h i) (y : L.Hom i j) := Classical.choose (L.product_exists x y)

omit [Nonempty T] in
theorem put_mul (t : T) (u : (L.stage t).C.Hom h i) (v : (L.stage t).C.Hom i j) :
    L.put t ((L.stage t).C.mul u v) = L.mul (L.put t u) (L.put t v) := by
  obtain ⟨s, x, y, hx, hy, he⟩ :=
    Classical.choose_spec (L.product_exists (L.put t u) (L.put t v))
  change L.put s _ = L.mul (L.put t u) (L.put t v) at he
  obtain ⟨r, ht, hs⟩ := exists_ge_ge t s
  rw [← he, ← L.forward ht, ← L.forward hs, Extension.mul, Extension.mul]
  rw [← L.forward hs, ← L.forward ht] at hx hy
  rw [L.put_inj r hx, L.put_inj r hy]

def union : Levels.{0} where
  Hom := L.Hom
  one := L.one
  mul := L.mul
  one_mul x := by
    obtain ⟨t, u, rfl⟩ := L.repr x
    rw [← L.put_one t, ← L.put_mul, one_mul]
  mul_one x := by
    obtain ⟨t, u, rfl⟩ := L.repr x
    rw [← L.put_one t, ← L.put_mul, mul_one]
  assoc x y z := by
    obtain ⟨s, u, v, rfl, rfl⟩ := L.pair x y
    obtain ⟨t, hst, w, rfl⟩ := L.later s z
    rw [← L.forward hst u, ← L.forward hst v, ← L.put_mul, ← L.put_mul,
      ← L.put_mul, ← L.put_mul, assoc]
  cancel x y z he := by
    obtain ⟨t, u, v, w, rfl, rfl, rfl⟩ := L.triple x y z
    rw [← L.put_mul, ← L.put_mul] at he
    rw [(L.stage t).C.cancel _ (L.put_inj t he)]
  down x := by
    obtain ⟨t, u, rfl⟩ := L.repr x
    exact (L.stage t).C.down u
  conical x y he := by
    obtain ⟨t, u, v, rfl, rfl⟩ := L.pair x y
    rw [← L.put_mul, ← L.put_one t] at he
    rw [(L.stage t).C.conical u v (L.put_inj t he), L.put_one]

def pos (t : T) (x : (L.stage t).C.Arrow h) : L.union.Arrow h :=
  ⟨x.dst, L.put t x.val⟩

theorem pos_repr (x : L.union.Arrow h) : ∃ t, ∃ u, L.pos t u = x := by
  obtain ⟨t, u, hu⟩ := L.repr x.val
  exact ⟨t, Arrow.mk x.dst u, congrArg (Arrow.mk x.dst) hu⟩

theorem pos_forward {s t : T} (hst : s ≤ t) (x : (L.stage s).C.Arrow h) :
    L.pos t ((emb (L.mono hst)).pos x) = L.pos s x :=
  congrArg (Arrow.mk x.dst) (L.forward hst x.val)

theorem pos_later (s : T) (x : L.union.Arrow h) :
    ∃ t, s ≤ t ∧ ∃ u, L.pos t u = x := by
  obtain ⟨r, u, rfl⟩ := L.pos_repr x
  exact ⟨max s r, le_max_left _ _, _, L.pos_forward (le_max_right _ _) u⟩

theorem pos_pair (x y : L.union.Arrow h) :
    ∃ t, ∃ u v, L.pos t u = x ∧ L.pos t v = y := by
  obtain ⟨s, u, rfl⟩ := L.pos_repr x
  obtain ⟨t, hst, v, rfl⟩ := L.pos_later s y
  exact ⟨t, _, v, L.pos_forward hst u, rfl⟩

theorem pos_triple (x y z : L.union.Arrow h) :
    ∃ t, ∃ u v w, L.pos t u = x ∧ L.pos t v = y ∧ L.pos t w = z := by
  obtain ⟨s, u, v, rfl, rfl⟩ := L.pos_pair x y
  obtain ⟨t, hst, w, rfl⟩ := L.pos_later s z
  exact ⟨t, _, _, w, L.pos_forward hst u, L.pos_forward hst v, rfl⟩

omit [Nonempty T] in
theorem factor (s : T) {x : (L.stage s).C.Hom h i} {y : (L.stage s).C.Hom h j}
    {z : L.Hom i j} (he : L.mul (L.put s x) z = L.put s y) :
    ∃ v, L.put s v = z ∧ (L.stage s).C.mul x v = y := by
  obtain ⟨t, hst, v, rfl⟩ := L.later s z
  rw [← L.forward hst x, ← L.forward hst y, ← L.put_mul] at he
  obtain ⟨u, hu, hv⟩ := (emb (L.mono hst)).factor x y v (L.put_inj t he)
  exact ⟨u, (L.forward hst u).symm.trans (congrArg (L.put t) hu), hv⟩

theorem pos_le {s : T} {x y : (L.stage s).C.Arrow h} :
    L.pos s x ≤ L.pos s y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨v, _, hv⟩ := L.factor s (x := x.val) (y := y.val) (z := z) hz
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨L.put s v, (L.put_mul s x.val v).symm.trans (congrArg (L.put s) hv)⟩

def extension (s : T) : Extension (L.stage s).C L.union where
  map := L.put s
  inj := fun e => L.put_inj s e
  one := L.put_one s
  mul := L.put_mul s
  factor _ _ _ e := L.factor s e
  overlap x y w hx hy := by
    obtain ⟨t, hst, v, rfl⟩ := L.pos_later s w
    change L.pos s x ≤ L.pos t v at hx
    change L.pos s y ≤ L.pos t v at hy
    rw [← L.pos_forward hst] at hx hy
    obtain ⟨z, hz, hz', hv⟩ := (emb (L.mono hst)).overlap x y v
      (L.pos_le.mp hx) (L.pos_le.mp hy)
    refine ⟨z, hz, hz', ?_⟩
    exact (L.pos_forward hst z).symm.trans_le (L.pos_le.mpr hv)

theorem union_joins : L.union.HasJoins := by
  intro h x y w hx hy
  obtain ⟨t, u, v, z, rfl, rfl, rfl⟩ := L.pos_triple x y w
  obtain ⟨_, hj⟩ := (L.stage t).joins u v z (L.pos_le.mp hx) (L.pos_le.mp hy)
  exact ⟨_, (L.extension t).pos_joins hj⟩

def limit : Chart I where
  C := L.union
  slot x := x.val
  inj := fun e => Subtype.ext e
  joins := L.union_joins
  drops k := by
    let t := Classical.arbitrary T
    exact ⟨L.put t (Classical.choice ((L.stage t).drops k))⟩

def inclusion (s : T) : Inclusion (L.stage s) L.limit where
  toExtension := L.extension s
  slots _ := rfl
  covers x y hy := by
    obtain ⟨t, hst, v, rfl⟩ := L.later s y
    obtain ⟨w, rfl⟩ := cover (L.mono hst) x v hy
    exact ⟨w, (L.forward hst w).symm⟩

theorem le_limit (s : T) : L.stage s ≤ L.limit := ⟨L.inclusion s⟩

theorem limit_exhaustive {i j} (x : L.limit.C.Hom i j) :
    ∃ s, ∃ y, (emb (L.le_limit s)).map y = x := by
  obtain ⟨s, y, rfl⟩ := L.repr x
  exact ⟨s, y, L.limit.inj (slot_emb _ y)⟩

end
end Chain
end Halving.Diagrams.Levels.Chart
