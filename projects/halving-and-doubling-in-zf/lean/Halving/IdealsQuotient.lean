/- Paper reference: Halving-and-doubling.latex, §5.
Local names of bounded rank are quotiented by forced equality. -/

import Halving.Ideals

/-!
# Quotients of admissible names

Admissibility at a position includes locality, the common rank bound and
forced membership in the input set. Equality is the local forced equality.
Decision lets the same name induce an injection after strengthening.
-/

namespace Halving

universe u v w

/-- The precise hypotheses on local names needed for the diagram of injections. -/
structure LocalNames (D : Type u) [PartialOrder D] (N : Type v) where
  adm : D → N → Prop
  eq : D → N → N → Prop
  equiv : ∀ r, Equivalence (eq r)
  mono : ∀ {r s x}, r ≤ s → adm s x → adm r x
  decide : ∀ {r s x y}, r ≤ s → adm s x → adm s y → (eq r x y ↔ eq s x y)
  inter : ∀ {r s t x y}, r ≤ s → r ≤ t → adm s x → adm t y → eq r x y →
    ∃ u, s ≤ u ∧ t ≤ u ∧ ∃ z, adm u z ∧ eq s z x ∧ eq t z y

namespace LocalNames

variable {D : Type u} [PartialOrder D] {N : Type v} (A : LocalNames D N)
variable {r s t : D}

/-- Equivalence relation on the name candidates at one condition. -/
def rel (r : D) : Setoid {x : N // A.adm r x} where
  r x y := A.eq r x.val y.val
  iseqv := ⟨fun _ => (A.equiv r).refl _, (A.equiv r).symm, (A.equiv r).trans⟩

/-- The local set of represented elements. -/
abbrev Rep (r : D) := Quotient (A.rel r)

def name (x : N) (hx : A.adm r x) : A.Rep r := Quotient.mk (A.rel r) ⟨x, hx⟩

@[simp] theorem name_eq {x y : N} (hx : A.adm r x) (hy : A.adm r y) :
    A.name x hx = A.name y hy ↔ A.eq r x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := A.rel r) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) h⟩

theorem exists_name (x : A.Rep r) : ∃ z : N, ∃ hz : A.adm r z, A.name z hz = x :=
  Quotient.inductionOn x fun z => ⟨z.val, z.property, rfl⟩

/-- Keep the same name when strengthening. -/
def incl (a : r ≤ s) : A.Rep s → A.Rep r :=
  Quotient.lift (fun x => A.name x.val (A.mono a x.property))
    fun x y h => (A.name_eq _ _).mpr ((A.decide a x.property y.property).mpr h)

@[simp] theorem incl_name (a : r ≤ s) (x : N) (hx : A.adm s x) :
    A.incl a (A.name x hx) = A.name x (A.mono a hx) := rfl

theorem incl_injective (a : r ≤ s) : Function.Injective (A.incl a) := by
  intro x y
  obtain ⟨u, hu, rfl⟩ := A.exists_name x
  obtain ⟨v, hv, rfl⟩ := A.exists_name y
  rw [A.incl_name, A.incl_name, A.name_eq, A.name_eq]
  exact (A.decide a hu hv).mp

/-- Pass from local names to the system of injections. -/
def system : LocalSystem D A.Rep where
  incl := A.incl
  inj := A.incl_injective
  incl_refl x := Quotient.inductionOn x fun _ => rfl
  incl_trans _ _ x := Quotient.inductionOn x fun _ => rfl
  inter a b x y := by
    obtain ⟨u, hu, rfl⟩ := A.exists_name x
    obtain ⟨v, hv, rfl⟩ := A.exists_name y
    intro h
    obtain ⟨t, c, d, w, hw, e, f⟩ :=
      A.inter a b hu hv ((A.name_eq (A.mono a hu) (A.mono b hv)).mp h)
    exact ⟨t, c, d, A.name w hw, (A.name_eq (A.mono c hw) hu).mpr e,
      (A.name_eq (A.mono d hw) hv).mpr f⟩

@[simp] theorem system_incl_name (a : r ≤ s) (x : N) (hx : A.adm s x) :
    A.system.incl a (A.name x hx) = A.name x (A.mono a hx) := rfl

/-- A witness of descent through the quotient is equivalent to a witness
using the original admissibility and equality tables. -/
theorem descends_name_iff (x : N) (hx : A.adm r x) (a : r ≤ s) :
    A.system.Descends (A.name x hx) a ↔ ∃ y, A.adm s y ∧ A.eq r y x := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨z, hz, rfl⟩ := A.exists_name y
    exact ⟨z, hz, (A.name_eq (A.mono a hz) hx).mp h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨A.name y hy, (A.name_eq (A.mono a hy) hx).mpr h⟩

end LocalNames
end Halving
