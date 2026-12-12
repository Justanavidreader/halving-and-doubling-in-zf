/- Paper reference: Halving-and-doubling.latex, §7.
Local matching tests extend to names locally equal to admissible representatives. -/

import Halving.IdealsMatching
import Halving.IdealsQuotient

/-!
# Applying local matchings to names

The input to the graph can be a name that is only locally equal to an
admissible name. The local comparison is then single-valued up to the
equality relation at that condition. We also identify its graph after
passage to any directed family on which evaluation decides that relation.
-/

namespace Halving.LocalNames

universe u v w

variable {D : Type u} [PartialOrder D] {N : Type v} (A : LocalNames D N)
variable (R : A.system.Table) {r s : D} {x y z : N}

/-- The test on the pair of admissible name codes. -/
def test (r : D) (x y : N) : Prop :=
  ∃ (hx : A.adm r x) (hy : A.adm r y),
    A.system.assembled R r (A.name x hx) (A.name y hy)

theorem test_iff (hx : A.adm r x) (hy : A.adm r y) :
    A.test R r x y ↔ A.system.assembled R r (A.name x hx) (A.name y hy) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hx, hy, h⟩⟩

theorem test_mono (a : r ≤ s) (h : A.test R s x y) : A.test R r x y := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨A.mono a hx, A.mono a hy, (A.system.assembled_incl R a _ _).mpr h⟩

/-- Activation at a condition allows arbitrary names for the endpoints. -/
def Active (r : D) (x y : N) : Prop :=
  ∃ u v, A.eq r x u ∧ A.eq r y v ∧ A.test R r u v

def Neighbours (r : D) (x y : N) : Prop :=
  A.Active R r x y ∨ A.Active R r y x

theorem active_of_test (h : A.test R r x y) : A.Active R r x y :=
  ⟨x, y, (A.equiv r).refl _, (A.equiv r).refl _, h⟩

theorem active_mono (eq_mono : ∀ {r s x y}, r ≤ s → A.eq s x y → A.eq r x y)
    (a : r ≤ s) (h : A.Active R s x y) : A.Active R r x y := by
  obtain ⟨u, v, e, f, t⟩ := h
  exact ⟨u, v, eq_mono a e, eq_mono a f, A.test_mono R a t⟩

theorem active_congr {x' y' : N} (ex : A.eq r x x') (ey : A.eq r y y') :
    A.Active R r x y ↔ A.Active R r x' y' := by
  have p := A.equiv r
  constructor
  · rintro ⟨u, v, e, f, h⟩
    exact ⟨u, v, p.trans (p.symm ex) e, p.trans (p.symm ey) f, h⟩
  · rintro ⟨u, v, e, f, h⟩
    exact ⟨u, v, p.trans ex e, p.trans ey f, h⟩

theorem neighbours_congr {x' y' : N} (ex : A.eq r x x') (ey : A.eq r y y') :
    A.Neighbours R r x y ↔ A.Neighbours R r x' y' :=
  or_congr (A.active_congr R ex ey) (A.active_congr R ey ex)

theorem neighbours_iff :
    A.Neighbours R r x y ↔
      ∃ u v, A.eq r x u ∧ A.eq r y v ∧ (A.test R r u v ∨ A.test R r v u) := by
  constructor
  · rintro (⟨u, v, e, f, h⟩ | ⟨v, u, f, e, h⟩)
    · exact ⟨u, v, e, f, Or.inl h⟩
    · exact ⟨u, v, e, f, Or.inr h⟩
  · rintro ⟨u, v, e, f, h | h⟩
    · exact Or.inl ⟨u, v, e, f, h⟩
    · exact Or.inr ⟨v, u, f, e, h⟩

variable (valid : ∀ I, IsOrientedMatching (R I))

include valid in
theorem test_cover (hx : A.adm r x) :
    ∃ y, A.adm r y ∧ (A.test R r x y ∨ A.test R r y x) := by
  obtain ⟨v, hv, _⟩ := (A.system.assembled_matching R valid r).unique (A.name x hx)
  obtain ⟨y, hy, rfl⟩ := A.exists_name v
  exact ⟨y, hy, hv.imp (A.test_iff R hx hy).mpr (A.test_iff R hy hx).mpr⟩

include valid in
theorem active_cover (hx : A.adm r x) :
    ∃ y, A.adm r y ∧ A.Neighbours R r x y := by
  obtain ⟨y, hy, h⟩ := A.test_cover R valid hx
  exact ⟨y, hy, h.imp (A.active_of_test R) (A.active_of_test R)⟩

include valid in
theorem active_asymm (h : A.Active R r x y) : ¬ A.Active R r y x := by
  obtain ⟨u, v, ex, ey, hu, hv, m⟩ := h
  rintro ⟨v', u', fy, fx, hv', hu', m'⟩
  have p := A.equiv r
  have e := (A.name_eq hu' hu).mpr (p.trans (p.symm fx) ex)
  have f := (A.name_eq hv' hv).mpr (p.trans (p.symm fy) ey)
  rw [e, f] at m'
  exact (A.system.assembled_matching R valid r).asymm m m'

private theorem adjacent (h : A.Neighbours R r x y) :
    ∃ u v, ∃ (hu : A.adm r u) (hv : A.adm r v), A.eq r x u ∧ A.eq r y v ∧
      (A.system.assembled R r (A.name u hu) (A.name v hv) ∨
       A.system.assembled R r (A.name v hv) (A.name u hu)) := by
  obtain ⟨u, v, e, f, h | h⟩ := (A.neighbours_iff R).mp h
  · obtain ⟨hu, hv, m⟩ := h
    exact ⟨u, v, hu, hv, e, f, Or.inl m⟩
  · obtain ⟨hv, hu, m⟩ := h
    exact ⟨u, v, hu, hv, e, f, Or.inr m⟩

include valid in
theorem neighbours_unique (h : A.Neighbours R r x y) (k : A.Neighbours R r x z) :
    A.eq r y z := by
  obtain ⟨u, v, hu, hv, e, f, m⟩ := A.adjacent R h
  obtain ⟨u', w, hu', hw, e', g, m'⟩ := A.adjacent R k
  have p := A.equiv r
  have h' := (A.name_eq hu' hu).mpr (p.trans (p.symm e') e)
  rw [h'] at m'
  have vw := ((A.system.assembled_matching R valid r).unique (A.name u hu)).unique m m'
  exact p.trans f (p.trans ((A.name_eq hv hw).mp vw) (p.symm g))

section Generic

variable {G : Set D} {Y : Type w}

/-- Values of admissible names on a directed family. -/
structure Values (G : Set D) (Y : Type w) where
  directed : DirectedOn (· ≥ ·) G
  val : ∀ r, r ∈ G → ∀ x, A.adm r x → Y
  decide : ∀ r hr x y hx hy, val r hr x hx = val r hr y hy ↔ A.eq r x y
  coherent : ∀ {r s} (hr : r ∈ G) (hs : s ∈ G) (a : r ≤ s) (x : N) (h : A.adm s x),
    val r hr x (A.mono a h) = val s hs x h
  cover : ∀ y : Y, ∃ r, ∃ hr : r ∈ G, ∃ x, ∃ hx, val r hr x hx = y

namespace Values

variable {A} (V : A.Values G Y)

def eval (r : D) (hr : r ∈ G) : A.Rep r → Y :=
  Quotient.lift (fun x => V.val r hr x.val x.property)
    (fun _ _ e => (V.decide _ _ _ _ _ _).mpr e)

@[simp] theorem eval_name (hr : r ∈ G) (x : N) (hx : A.adm r x) :
    V.eval r hr (A.name x hx) = V.val r hr x hx := rfl

/-- Evaluation respects the local quotient and is injective on it. -/
def evaluation : A.system.Evaluation G Y where
  directed := V.directed
  eval := V.eval
  injective r hr := by
    intro x y
    obtain ⟨u, hu, rfl⟩ := A.exists_name x
    obtain ⟨v, hv, rfl⟩ := A.exists_name y
    exact fun h => (A.name_eq hu hv).mpr ((V.decide r hr u v hu hv).mp h)
  coherent hr hs a x := by
    obtain ⟨u, hu, rfl⟩ := A.exists_name x
    exact V.coherent hr hs a u hu
  cover y := by
    obtain ⟨r, hr, x, hx, e⟩ := V.cover y
    exact ⟨r, hr, A.name x hx, e⟩

variable (R : A.system.Table)

/-- The union of the evaluated name tests is exactly the assembled graph. -/
theorem edge_iff (x y : Y) :
    V.evaluation.edge (A.system.assembled R) x y ↔
      ∃ r, ∃ hr : r ∈ G, ∃ u v, ∃ (hu : A.adm r u) (hv : A.adm r v),
        V.val r hr u hu = x ∧ V.val r hr v hv = y ∧ A.test R r u v := by
  constructor
  · rintro ⟨r, hr, p, q, e, f, h⟩
    obtain ⟨u, hu, rfl⟩ := A.exists_name p
    obtain ⟨v, hv, rfl⟩ := A.exists_name q
    exact ⟨r, hr, u, v, hu, hv, e, f, hu, hv, h⟩
  · rintro ⟨r, hr, u, v, hu, hv, e, f, h⟩
    exact ⟨r, hr, A.name u hu, A.name v hv, e, f, (A.test_iff R hu hv).mp h⟩

end Values
end Generic
end Halving.LocalNames
