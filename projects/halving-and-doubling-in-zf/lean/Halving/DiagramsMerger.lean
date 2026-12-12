/- Paper reference: Halving-and-doubling.latex, Appendix A.1.
An arrow from a higher level realizes each prescribed overlap. -/

import Halving.DiagramsCones

/-!
# Adjoining a merging diagram below a strictly higher level

The old cones are glued along prescribed pairs of positions with common
target. A witness at any pair of positions supplies the entire overlap.
Equality of the quotient classes is exactly the supplied relation.
-/

namespace Halving.Diagrams.Levels

universe u

variable {J : Type u} {h i j l r H : ℕ}

/-- A tagged position ending at the indicated level. -/
abbrev Tagged (C : Levels.{u}) (q : J → ℕ) (t : ℕ) := Σ i, C.Hom (q i) t

/-- Each pair of copies with nonempty overlap meets along a prescribed
cone. For equal indices one uses the entire cone of the identity. -/
structure Plan (C : Levels.{u}) (q : J → ℕ) where
  eqv : ∀ t, Setoid (C.Tagged q t)
  overlap : ∀ ⦃i j : J⦄ ⦃t⦄ (x : C.Hom (q i) t) (y : C.Hom (q j) t),
    (eqv t).r ⟨i, x⟩ ⟨j, y⟩ →
    ∃ r, ∃ a : C.Hom (q i) r, ∃ b : C.Hom (q j) r,
      ∀ ⦃l⦄ (u : C.Hom (q i) l) (v : C.Hom (q j) l),
        (eqv l).r ⟨i, u⟩ ⟨j, v⟩ ↔ ∃ z, C.mul a z = u ∧ C.mul b z = v

namespace Plan

variable {C : Levels.{u}} {q : J → ℕ} (D : C.Plan q)

abbrev Spot (j : ℕ) := Quotient (D.eqv j)

def spot (s : J) (x : C.Hom (q s) j) : D.Spot j := Quotient.mk _ ⟨s, x⟩

theorem spot_eq {s t : J} {x : C.Hom (q s) j} {y : C.Hom (q t) j} :
    D.spot s x = D.spot t y ↔ (D.eqv j).r ⟨s, x⟩ ⟨t, y⟩ := Quotient.eq

theorem spot_injective (s : J) :
    Function.Injective (D.spot (j := j) s) := by
  intro u v he
  obtain ⟨r, a, b, hr⟩ := D.overlap _ _ (D.spot_eq.mp he)
  obtain ⟨z, ha, hb⟩ := (hr u v).mp (D.spot_eq.mp he)
  obtain ⟨w, hw, hw'⟩ := (hr u u).mp ((D.eqv _).refl _)
  have hz := C.cancel a (ha.trans hw.symm)
  exact hw'.symm.trans ((congrArg (C.mul b) hz.symm).trans hb)

theorem rel_mul (x y : C.Tagged q i) (hxy : (D.eqv i).r x y) (u : C.Hom i j) :
    D.spot x.1 (C.mul x.2 u) = D.spot y.1 (C.mul y.2 u) := by
  obtain ⟨r, a, b, hr⟩ := D.overlap x.2 y.2 hxy
  obtain ⟨z, ha, hb⟩ := (hr _ _).mp hxy
  exact D.spot_eq.mpr ((hr _ _).mpr ⟨C.mul z u,
    by rw [← C.assoc, ha], by rw [← C.assoc, hb]⟩)

/-- Right continuation in the quotient of copies. -/
def post (s : D.Spot i) (u : C.Hom i j) : D.Spot j :=
  Quotient.lift (fun x => D.spot x.1 (C.mul x.2 u)) (fun x y h => D.rel_mul x y h u) s

theorem spot_post (t : J) (x : C.Hom (q t) i) (u : C.Hom i j) :
    D.post (D.spot t x) u = D.spot t (C.mul x u) := rfl

theorem post_one (s : D.Spot i) : D.post s (C.one i) = s := by
  induction s using Quotient.inductionOn with
  | h x => exact congrArg (D.spot x.1) (C.mul_one x.2)

theorem post_assoc (s : D.Spot i) (u : C.Hom i j) (v : C.Hom j l) :
    D.post (D.post s u) v = D.post s (C.mul u v) := by
  induction s using Quotient.inductionOn with
  | h x => exact congrArg (D.spot x.1) (C.assoc x.2 u v)

theorem post_injective (s : D.Spot i) :
    Function.Injective (D.post (j := j) s) := by
  induction s using Quotient.inductionOn with
  | h x =>
    intro u v e
    exact C.cancel x.2 (D.spot_injective x.1 (a₁ := C.mul x.2 u) (a₂ := C.mul x.2 v) e)

variable (high : ∀ s, q s < H)

include high

theorem low (s : D.Spot i) : i < H := by
  induction s using Quotient.inductionOn with
  | h x => exact lt_of_le_of_lt (C.down x.2) (high x.1)

omit high

/-- An old arrow or the normal form x lᵢ y, written as (x,[i,y]). -/
inductive Form (H : ℕ) : ℕ → ℕ → Type u where
  | old : {i j : ℕ} → C.Hom i j → Form H i j
  | fresh : {i j : ℕ} → C.Hom i H → D.Spot j → Form H i j

namespace Form

variable {D}
include high

theorem down (w : D.Form H i j) : j ≤ i := by
  cases w with
  | old u => exact C.down u
  | fresh x s => exact (D.low high s).le.trans (C.down x)

def mul : D.Form H h i → D.Form H i j → D.Form H h j
  | old x, old u => old (C.mul x u)
  | old x, fresh y s => fresh (C.mul x y) s
  | fresh x s, old u => fresh x (D.post s u)
  | fresh _ s, fresh y _ => ((D.low high s).not_ge (C.down y)).elim

theorem assoc (x : D.Form H h i) (y : D.Form H i j) (z : D.Form H j l) :
    mul high (mul high x y) z = mul high x (mul high y z) := by
  cases x with
  | old x =>
    cases y with
    | old y =>
      cases z with
      | old z => exact congrArg old (C.assoc x y z)
      | fresh z s => exact congrArg (fun w => fresh w s) (C.assoc x y z)
    | fresh y s =>
      cases z with
      | old _ => rfl
      | fresh z _ => exact ((D.low high s).not_ge (C.down z)).elim
  | fresh x s =>
    cases y with
    | old y =>
      cases z with
      | old z => exact congrArg (fresh x) (D.post_assoc s y z)
      | fresh z _ => exact ((D.low high s).not_ge ((C.down z).trans (C.down y))).elim
    | fresh y _ => exact ((D.low high s).not_ge (C.down y)).elim

theorem cancel (x : D.Form H h i) {y z : D.Form H i j}
    (he : mul high x y = mul high x z) : y = z := by
  cases x with
  | old x =>
    cases y <;> cases z <;> simp only [mul, old.injEq, fresh.injEq, reduceCtorEq] at he
    · exact congrArg old (C.cancel x he)
    · exact congrArg₂ fresh (C.cancel x he.1) he.2
  | fresh x s =>
    cases y with
    | fresh y _ => exact ((D.low high s).not_ge (C.down y)).elim
    | old y =>
      cases z with
      | fresh z _ => exact ((D.low high s).not_ge (C.down z)).elim
      | old z => exact congrArg old (D.post_injective s (fresh.inj he).2)

end Form

include high

def merged : Levels.{u} where
  Hom i j := D.Form H i j
  one i := Form.old (C.one i)
  mul := Form.mul high
  one_mul x := by
    cases x with
    | old x => exact congrArg Form.old (C.one_mul x)
    | fresh x s => exact congrArg (fun z => Form.fresh z s) (C.one_mul x)
  mul_one x := by
    cases x with
    | old x => exact congrArg Form.old (C.mul_one x)
    | fresh x s => exact congrArg (Form.fresh x) (D.post_one s)
  assoc := Form.assoc high
  cancel := Form.cancel high
  down := Form.down high
  conical x y he := by
    cases x with
    | fresh x s => exact ((D.low high s).not_ge (C.down x)).elim
    | old x =>
      cases y with
      | fresh y s => exact ((D.low high s).not_ge (C.down y)).elim
      | old y => exact congrArg Form.old (C.conical x y (Form.old.inj he))

theorem merged_countable [Countable J] (hc : ∀ i j, Countable (C.Hom i j)) :
    Countable ((D.merged high).Hom i j) := by
  let _ : ∀ i j, Countable (C.Hom i j) := hc
  let f : C.Hom i j ⊕ (C.Hom i H × D.Spot j) → D.Form H i j :=
    Sum.elim Form.old (fun p => Form.fresh p.1 p.2)
  suffices Function.Surjective f from this.countable
  intro w
  cases w with
  | old u => exact ⟨Sum.inl u, rfl⟩
  | fresh x s => exact ⟨Sum.inr (x, s), rfl⟩

def includeOld (x : C.Arrow h) : (D.merged high).Arrow h := ⟨x.dst, Form.old x.val⟩

def fresh (x : C.Hom h H) (s : D.Spot i) : (D.merged high).Arrow h := ⟨i, Form.fresh x s⟩

def shadow (x : (D.merged high).Arrow h) : C.Arrow h :=
  match x with
  | ⟨j, Form.old u⟩ => ⟨j, u⟩
  | ⟨_, Form.fresh v _⟩ => ⟨H, v⟩

theorem old_le (x : C.Arrow h) (y : (D.merged high).Arrow h) :
    D.includeOld high x ≤ y ↔ x ≤ D.shadow high y := by
  rcases y with ⟨r, y⟩
  cases y with
  | old u =>
    constructor
    · rintro ⟨v, hv⟩
      cases v with
      | old v => exact ⟨v, Form.old.inj hv⟩
      | fresh _ _ => cases hv
    · rintro ⟨v, hv⟩
      exact ⟨Form.old v, congrArg Form.old hv⟩
  | fresh w s =>
    constructor
    · rintro ⟨v, hv⟩
      cases v with
      | old _ => cases hv
      | fresh v _ => exact ⟨v, (Form.fresh.inj hv).1⟩
    · rintro ⟨v, hv⟩
      exact ⟨Form.fresh v s, congrArg (fun z => Form.fresh z s) hv⟩

theorem old_le_iff {x y : C.Arrow h} :
    D.includeOld high x ≤ D.includeOld high y ↔ x ≤ y := D.old_le high x _

theorem old_factors {x : C.Hom h i} {y : C.Hom h j} {v : D.Form H i j}
    (he : Form.mul high (Form.old x) v = Form.old y) : ∃ t, v = Form.old t ∧ C.mul x t = y := by
  cases v with
  | old v => exact ⟨v, rfl, Form.old.inj he⟩
  | fresh _ _ => cases he

theorem old_joins {x y z : C.Arrow h} (hz : Joins x y z) :
    Joins (D.includeOld high x) (D.includeOld high y) (D.includeOld high z) :=
  ⟨(D.old_le_iff high).mpr hz.left, (D.old_le_iff high).mpr hz.right, fun _ hx hy =>
    (D.old_le high _ _).mpr (hz.least ((D.old_le high _ _).mp hx) ((D.old_le high _ _).mp hy))⟩

theorem fresh_extension {x : C.Hom h H} {s : D.Spot i}
    {w : (D.merged high).Arrow h} (h₁ : D.fresh high x s ≤ w) :
    ∃ u : C.Hom i w.dst, w.val = Form.fresh x (D.post s u) := by
  obtain ⟨v, hv⟩ := h₁
  cases v with
  | old u => exact ⟨u, hv.symm⟩
  | fresh y _ => exact ((D.low high s).not_ge (C.down y)).elim

theorem fresh_shadow {x : C.Hom h H} {s : D.Spot i}
    {w : (D.merged high).Arrow h} (hw : D.fresh high x s ≤ w) :
    D.shadow high w = Arrow.mk H x := by
  obtain ⟨u, hu⟩ := D.fresh_extension high hw
  exact congrArg (D.shadow high) (congrArg (Arrow.mk w.dst) hu)

/-- The individual old diagrams with a common initial arrow. -/
def place (u : C.Hom h H) (s : J) (x : C.Arrow (q s)) : (D.merged high).Arrow h :=
  D.fresh high u (D.spot s x.val)

theorem place_le {u : C.Hom h H} {s : J} {x y : C.Arrow (q s)} (hxy : x ≤ y) :
    D.place high u s x ≤ D.place high u s y := by
  obtain ⟨v, hv⟩ := hxy
  exact ⟨Form.old v, congrArg (Form.fresh u) (congrArg (D.spot s) hv)⟩

theorem place_extension {u : C.Hom h H} {s : J} {x : C.Arrow (q s)}
    {w : (D.merged high).Arrow h} (hx : D.place high u s x ≤ w) :
    ∃ y : C.Arrow (q s), x ≤ y ∧ D.place high u s y = w := by
  obtain ⟨v, hv⟩ := D.fresh_extension high hx
  exact ⟨Arrow.mk w.dst (C.mul x.val v), ⟨v, rfl⟩, congrArg (Arrow.mk w.dst) hv.symm⟩

theorem place_eq (u : C.Hom h H) {s t : J} {x : C.Hom (q s) i} {y : C.Hom (q t) i} :
    D.place high u s (Arrow.mk i x) = D.place high u t (Arrow.mk i y) ↔
      (D.eqv i).r ⟨s, x⟩ ⟨t, y⟩ := by
  constructor
  · intro he
    have he' : Form.fresh u (D.spot s x) = Form.fresh u (D.spot t y) :=
      eq_of_heq (Arrow.mk.inj he).2
    exact D.spot_eq.mp (Form.fresh.inj he').2
  · intro he
    exact congrArg (Arrow.mk i) (congrArg (Form.fresh u) (D.spot_eq.mpr he))

/-- Positions rooted at actual new arrows rather than pair representatives. -/
def link (s : J) : (D.merged high).Hom H (q s) :=
  Form.fresh (C.one H) (D.spot s (C.one (q s)))

theorem link_front (s : J) (x : C.Arrow (q s)) :
    (D.merged high).front (D.link high s) (D.includeOld high x) =
      D.place high (C.one H) s x := by
  exact congrArg (Arrow.mk x.dst)
    (congrArg (Form.fresh (C.one H)) (congrArg (D.spot s) (C.one_mul x.val)))

theorem links_exact {s t : J} {x : C.Hom (q s) i} {y : C.Hom (q t) i} :
    Form.mul high (D.link high s) (Form.old x) = Form.mul high (D.link high t) (Form.old y) ↔
      (D.eqv i).r ⟨s, x⟩ ⟨t, y⟩ := by
  change Form.fresh (C.one H) (D.spot s (C.mul (C.one (q s)) x)) =
    Form.fresh (C.one H) (D.spot t (C.mul (C.one (q t)) y)) ↔ _
  rw [C.one_mul, C.one_mul, Form.fresh.injEq, and_iff_right rfl]
  exact D.spot_eq

/-- For a pair of copies with an overlap, all intersections are computed
inside the same continuation diagram. -/
theorem overlap_positions {u : C.Hom h H} {s t : J}
    {X : C.Arrow (q s)} {Y : C.Arrow (q t)}
    (he : D.place high u s X = D.place high u t Y) :
    ∃ r, ∃ a : C.Hom (q s) r, ∃ b : C.Hom (q t) r,
      ∀ (x : C.Arrow (q s)) (y : C.Arrow (q t)),
        D.place high u s x = D.place high u t y ↔
          ∃ z, C.front a z = x ∧ C.front b z = y := by
  rcases X with ⟨i, X⟩
  rcases Y with ⟨j, Y⟩
  have hij : i = j := congrArg Arrow.dst he
  subst j
  obtain ⟨r, a, b, hr⟩ := D.overlap _ _ ((D.place_eq high u).mp he)
  refine ⟨r, a, b, ?_⟩
  rintro ⟨l, x⟩ ⟨m, y⟩
  constructor
  · intro hxy
    have hlm : l = m := congrArg Arrow.dst hxy
    subst m
    obtain ⟨v, ha, hb⟩ := (hr x y).mp ((D.place_eq high u).mp hxy)
    exact ⟨Arrow.mk l v, congrArg (Arrow.mk l) ha, congrArg (Arrow.mk l) hb⟩
  · rintro ⟨⟨p, z⟩, hx, hy⟩
    have he' : D.place high u s (C.front a (Arrow.mk p z)) =
        D.place high u t (C.front b (Arrow.mk p z)) :=
      (D.place_eq high u).mpr ((hr _ _).mpr ⟨z, rfl, rfl⟩)
    rw [hx, hy] at he'
    exact he'

variable (oldJoins : C.HasJoins)

include oldJoins

/-- First intersect each input cone with the pairwise overlap. Then
intersect their two residual cones in its continuation diagram. -/
theorem placed_join {u : C.Hom h H} {s t : J} {X : C.Arrow (q s)} {Y : C.Arrow (q t)}
    {w : (D.merged high).Arrow h}
    (hx : D.place high u s X ≤ w) (hy : D.place high u t Y ≤ w) :
    ∃ z, Joins (D.place high u s X) (D.place high u t Y) z := by
  obtain ⟨U, hU, eU⟩ := D.place_extension high hx
  obtain ⟨V, hV, eV⟩ := D.place_extension high hy
  have he := eU.trans eV.symm
  obtain ⟨r, a, b, pos⟩ := D.overlap_positions high he
  obtain ⟨W, e₁, e₂⟩ := (pos U V).mp he
  rw [← e₁] at hU
  rw [← e₂] at hV
  obtain ⟨x, jx⟩ := oldJoins _ _ _ hU (C.le_front a W)
  obtain ⟨y, jy⟩ := oldJoins _ _ _ hV (C.le_front b W)
  obtain ⟨A, rfl⟩ := C.front_of_le jx.right
  obtain ⟨B, rfl⟩ := C.front_of_le jy.right
  have ta := (C.front_le_iff a).mp (jx.least hU (C.le_front _ W))
  have tb := (C.front_le_iff b).mp (jy.least hV (C.le_front _ W))
  obtain ⟨Z, jz⟩ := oldJoins _ _ W ta tb
  have ez := (pos (C.front a Z) (C.front b Z)).mpr ⟨Z, rfl, rfl⟩
  refine ⟨D.place high u s (C.front a Z), ?_, ?_, ?_⟩
  · exact D.place_le high (jx.left.trans ((C.front_le_iff a).mpr jz.left))
  · rw [ez]
    exact D.place_le high (jy.left.trans ((C.front_le_iff b).mpr jz.right))
  · intro v hxv hyv
    obtain ⟨X', hX', eX'⟩ := D.place_extension high hxv
    obtain ⟨Y', hY', eY'⟩ := D.place_extension high hyv
    obtain ⟨V', ha, hb⟩ := (pos _ _).mp (eX'.trans eY'.symm)
    rw [← ha] at hX' eX'
    rw [← hb] at hY'
    have av := (C.front_le_iff a).mp (jx.least hX' (C.le_front _ V'))
    have bv := (C.front_le_iff b).mp (jy.least hY' (C.le_front _ V'))
    rw [← eX']
    exact D.place_le high ((C.front_le_iff a).mpr (jz.least av bv))

theorem merged_joins : (D.merged high).HasJoins := by
  intro h x y w hx hy
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  cases x with
  | old x =>
    have hu := (D.old_le high (Arrow.mk i x) w).mp hx
    cases y with
    | old y =>
      have hv := (D.old_le high (Arrow.mk j y) w).mp hy
      obtain ⟨_, hj⟩ := oldJoins _ _ _ hu hv
      exact ⟨_, D.old_joins high hj⟩
    | fresh y s =>
      rw [D.fresh_shadow high (x := y) (s := s) hy] at hu
      exact ⟨_, Joins.of_le ((D.old_le high (Arrow.mk i x) _).mpr hu)⟩
  | fresh x s =>
    have hu := D.fresh_shadow high (x := x) (s := s) hx
    cases y with
    | old y =>
      have hv := (D.old_le high (Arrow.mk j y) w).mp hy
      rw [hu] at hv
      exact ⟨_, (Joins.of_le ((D.old_le high (Arrow.mk j y) (D.fresh high x s)).mpr hv)).symm⟩
    | fresh y t =>
      have hv := D.fresh_shadow high (x := y) (s := t) hy
      have he : x = y := eq_of_heq (Arrow.mk.inj (hu.symm.trans hv)).2
      subst y
      induction s using Quotient.inductionOn with
      | h u =>
        induction t using Quotient.inductionOn with
        | h v =>
          exact D.placed_join high oldJoins (u := x) (s := u.1) (t := v.1)
            (X := Arrow.mk i u.2) (Y := Arrow.mk j v.2) hx hy

end Plan

def HasFinMergers (C : Levels.{0}) : Prop :=
  ∀ {n : ℕ} (q : Fin n → ℕ) (P : C.Plan q) (H : ℕ), (∀ i, q i < H) →
    ∃ link : ∀ i, C.Hom H (q i), ∀ i j l (x : C.Hom (q i) l) (y : C.Hom (q j) l),
      C.mul (link i) x = C.mul (link j) y ↔ (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩

end Halving.Diagrams.Levels
