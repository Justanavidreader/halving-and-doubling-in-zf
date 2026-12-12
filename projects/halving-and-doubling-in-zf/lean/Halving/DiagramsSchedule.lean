/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
A schedule names earlier stages and their requests. -/

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum

open Cardinal Ordinal
open scoped Cardinal Ordinal

/-!
# Scheduling the diagram extensions

A step names an earlier stage and a code for a request at that stage. Every
pair has a full-sized family of later execution times. Countable lists of
parameters fit into some stage. The two properties are separate: the latter
uses uncountable cofinality, the former only that the order is initial.

Under CH we can take the first uncountable ordinal and all proper initial
segments are countable. The initial ordinal of the continuum supports the
same scheduling without CH, by König's theorem.
-/

namespace Halving.Diagrams

/-- The schedule is independent of the particular coding of the requests.
The second coordinate decodes into a sequence of natural numbers. -/
structure Schedule (I : Type) [LinearOrder I] where
  atStage : I → I × I
  repeats : ∀ i code, ∃ g : I ↪ I, ∀ j, i < g j ∧ atStage (g j) = (i, code)
  bound : ∀ a : ℕ → I, ∃ j, ∀ n, a n < j
  codes : I ≃ (ℕ → ℕ)

namespace Schedule

variable {I : Type} [LinearOrder I]

/-- Countable lists have a common strict upper bound. -/
theorem upper (h : ℵ₀ < Order.cof I) (a : ℕ → I) : ∃ j, ∀ n, a n < j := by
  by_contra! hn
  have hc : IsCofinal (Set.range a) := by
    intro j
    obtain ⟨n, hnj⟩ := hn j
    exact ⟨a n, ⟨n, rfl⟩, hnj⟩
  exact h.not_ge ((Order.cof_le hc).trans (mk_range_le.trans (le_of_eq mk_nat)))

/-- Remove the repetition tags which occur on or before stage i. The
remaining tags still have the cardinality of the full index type. -/
theorem later [Infinite I] (small : ∀ i : I, #(Set.Iic i) < #I)
    (e : I ≃ I × I × I) (i code : I) :
    ∃ g : I ↪ I, ∀ j, i < g j ∧ ((e (g j)).1, (e (g j)).2.1) = (i, code) := by
  let bad := (fun x => (e x).2.2) '' Set.Iic i
  have less : #bad < #I := mk_image_le.trans_lt (small i)
  obtain ⟨tags⟩ := Cardinal.eq.mp (mk_compl_of_infinite bad less).symm
  let slot (j : I) := e.symm (i, code, (tags j).val)
  have key (j : I) : e (slot j) = (i, code, (tags j).val) := e.apply_symm_apply _
  have inj : Function.Injective slot := by
    intro j k h
    apply tags.injective
    apply Subtype.ext
    have h' := congrArg e h
    rw [key, key] at h'
    exact congrArg (fun x : I × I × I => x.2.2) h'
  refine ⟨⟨slot, inj⟩, fun j => ?_⟩
  change i < slot j ∧ ((e (slot j)).1, (e (slot j)).2.1) = (i, code)
  rw [key]
  refine ⟨lt_of_not_ge (fun h => (tags j).property ?_), rfl⟩
  exact ⟨slot j, h, by exact congrArg (fun x : I × I × I => x.2.2) (key j)⟩

/-- All that is needed to construct the schedule is an initial well-order
of the size of the continuum. -/
noncomputable def ofInitial [WellFoundedLT I]
    (initial : (#I).ord = typeLT I) (size : #I = 𝔠) : Schedule I := by
  have large : ℵ₀ ≤ #I := size.symm ▸ aleph0_le_continuum
  have _ : Infinite I := aleph0_le_mk_iff.mp large
  have triple : #I = #(I × I × I) := by
    simp only [mk_prod, Cardinal.lift_id, mul_eq_self large]
  let e := (Cardinal.eq.mp triple).some
  refine ⟨fun x => ((e x).1, (e x).2.1), later (fun i => mk_Iic_lt i initial large) e,
    upper ?_, (Cardinal.eq.mp ?_).some⟩
  · rw [← Ordinal.cof_type, ← initial, size, ← two_power_aleph0]
    exact lt_cof_ord_power le_rfl (by simp)
  · simp only [mk_arrow, Cardinal.lift_id, mk_nat, aleph0_power_aleph0, size]

/-- The first uncountable ordinal, with its well-order in Type 0. -/
abbrev Stage : Type := Ordinal.ToType ω₁

theorem stage_card : #Stage = ℵ₁ := by rw [mk_toType, card_omega]

instance stage_infinite : Infinite Stage :=
  aleph0_le_mk_iff.mp (by rw [stage_card]; exact aleph0_lt_aleph_one.le)

theorem stage_initial : (#Stage).ord = typeLT Stage := by
  rw [stage_card, ord_aleph, type_toType]

theorem small (i : Stage) : (Set.Iic i).Countable := by
  have big : ℵ₀ ≤ #Stage := by rw [stage_card]; exact aleph0_lt_aleph_one.le
  have h := mk_Iic_lt i stage_initial big
  rw [stage_card] at h
  exact Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h))

noncomputable def underCH (ch : 𝔠 = ℵ₁) : Schedule Stage :=
  ofInitial stage_initial (stage_card.trans ch.symm)

/-- A second index order which supports the same requests even without CH. -/
abbrev BigStage : Type := Cardinal.continuum.ord.ToType

theorem big_card : #BigStage = 𝔠 := mk_ord_toType _

instance big_infinite : Infinite BigStage :=
  aleph0_le_mk_iff.mp (by rw [big_card]; exact aleph0_le_continuum)

noncomputable def general : Schedule BigStage :=
  ofInitial (by rw [big_card, type_toType]) big_card

end Schedule
end Halving.Diagrams
