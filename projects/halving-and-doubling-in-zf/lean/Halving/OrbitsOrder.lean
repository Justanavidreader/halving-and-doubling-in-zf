/- Paper reference: Halving-and-doubling.latex, §7.
Ground well-orders and bounded ordinal pairings select orbit partners uniformly. -/

import Halving.OrbitsBasic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Ordinal.Basic

/-!
The fixed ground choices used in the orbit argument. Given a well-order of the code
type, one only needs a table of matchings of ordinals bounded by its order type.
Subsets of the code type may themselves be new in the extension.
-/

namespace Halving

universe u v

namespace IsOrientedMatching

private theorem boolMatching (B : Type u) :
    IsOrientedMatching (fun x y : Bool × B => x.1 = false ∧ y.1 = true ∧ x.2 = y.2) := by
  constructor
  · rintro x y ⟨_, h, _⟩ ⟨k, _, _⟩
    cases k.symm.trans h
  · rintro ⟨b, x⟩
    refine ⟨(!b, x), by cases b <;> simp, ?_⟩
    rintro ⟨a, y⟩
    cases a <;> cases b <;> simp [eq_comm]

/-- Here `Nat.card` is zero on infinite types, so a single condition includes
both the infinite and finite-even cases. Choice is used in the ambient universe. -/
theorem exists_of_even (A : Type u) (h : Even (Nat.card A)) :
    ∃ R : A → A → Prop, IsOrientedMatching R := by
  classical
  cases finite_or_infinite A with
  | inl hf =>
    let := Fintype.ofFinite A
    obtain ⟨n, hn⟩ := h
    have eq : Fintype.card A = Fintype.card (Bool × Fin n) := by
      simpa [Nat.card_eq_fintype_card, two_mul] using hn
    exact ⟨_, (boolMatching _).pullback (Fintype.equivOfCardEq eq)⟩
  | inr hi =>
    have eq : Cardinal.mk A = Cardinal.mk (Bool × A) := by
      rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_uzero, Cardinal.lift_ofNat]
      apply Eq.symm
      apply Cardinal.mul_eq_right (Cardinal.aleph0_le_mk A)
      · exact le_trans (by simp : (2 : Cardinal.{u}) ≤ Cardinal.aleph0)
          (Cardinal.aleph0_le_mk A)
      · simp
    obtain ⟨e⟩ := Cardinal.eq.mp eq
    exact ⟨_, (boolMatching _).pullback e⟩

end IsOrientedMatching

/-- A table indexed only by ordinals. No choice function on arbitrary subsets
of the code type is included in this datum. -/
structure OrdinalPairings (bound : Ordinal.{u}) where
  edge : ∀ o : Ordinal.{u}, o ≤ bound → Set.Iio o → Set.Iio o → Prop
  valid : ∀ o h, Even (Nat.card (Set.Iio o)) → IsOrientedMatching (edge o h)

namespace OrdinalPairings

theorem exists_table (bound : Ordinal.{u}) : Nonempty (OrdinalPairings bound) := by
  classical
  refine ⟨⟨fun o _ => if h : Even (Nat.card (Set.Iio o)) then
      (IsOrientedMatching.exists_of_even _ h).choose else fun _ _ => False, ?_⟩⟩
  intro o ho he
  rw [dite_eq_left he]
  exact (IsOrientedMatching.exists_of_even _ he).choose_spec

variable {C : Type u} {r : C → C → Prop} [IsWellOrder C r]
    (book : OrdinalPairings (Ordinal.type r))

private theorem type_le (r : C → C → Prop) [IsWellOrder C r] (s : Set C) :
    Ordinal.type (Subrel r (· ∈ s)) ≤ Ordinal.type r :=
  RelEmbedding.ordinal_type_le ⟨⟨Subtype.val, Subtype.val_injective⟩, by intros; rfl⟩

/-- The table entry on the ordinal of the suborder on `s`, reindexed by `s`. -/
def indexed (s : Set C) (a b : s) : Prop :=
  let e := (Ordinal.enum (Subrel r (· ∈ s))).toEquiv.symm
  book.edge _ (type_le r s) (e a) (e b)

theorem indexed_valid (s : Set C) (h : Even (Nat.card s)) :
    IsOrientedMatching (book.indexed s) := by
  let e := (Ordinal.enum (Subrel r (· ∈ s))).toEquiv.symm
  have he : Even (Nat.card (Set.Iio (Ordinal.type (Subrel r (· ∈ s))))) := by
    rw [← Nat.card_congr e]
    exact h
  exact (book.valid _ (type_le r s) he).pullback e

/-- Regard the indexed relation as an edge predicate on the common code type. -/
def onSet (s : Set C) (a b : C) : Prop :=
  ∃ (ha : a ∈ s) (hb : b ∈ s), book.indexed s ⟨a, ha⟩ ⟨b, hb⟩

theorem onSet_asymm {s : Set C} (h : Even (Nat.card s)) {a b : C}
    (hab : book.onSet s a b) : ¬book.onSet s b a := by
  obtain ⟨ha, hb, hab⟩ := hab
  rintro ⟨_, _, hba⟩
  exact (book.indexed_valid s h).asymm hab hba

theorem onSet_unique {s : Set C} (h : Even (Nat.card s)) {a : C} (ha : a ∈ s) :
    ∃! b, book.onSet s a b ∨ book.onSet s b a := by
  obtain ⟨⟨b, hb⟩, hr, hu⟩ := (book.indexed_valid s h).unique ⟨a, ha⟩
  refine ⟨b, hr.imp (fun h => ⟨ha, hb, h⟩) (fun h => ⟨hb, ha, h⟩), ?_⟩
  rintro c (⟨_, hc, h⟩ | ⟨hc, _, h⟩)
  · exact congrArg Subtype.val (hu ⟨c, hc⟩ (Or.inl h))
  · exact congrArg Subtype.val (hu ⟨c, hc⟩ (Or.inr h))

end OrdinalPairings
end Halving
