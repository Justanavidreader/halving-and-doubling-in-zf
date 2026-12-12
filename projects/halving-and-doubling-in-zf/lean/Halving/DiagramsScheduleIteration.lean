/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Well-ordered iteration needs upper bounds but not unique limits. -/

import Mathlib.Order.WellFounded
import Mathlib.Order.Interval.Set.Basic

/-!
# Iterating diagram operations along a well-order

The preorder of states need only supply an upper bound for each admissible
history and an admissible next step. Upper bounds need not be unique, and
nothing requires the preorder to be antisymmetric.
-/

namespace Halving.Diagrams

universe u v

variable {I : Type u} [LinearOrder I] [WellFoundedLT I] {S : Type v} [Preorder S]

/-- Build a coherent family of before and after states. At each index the
before state extends every earlier after state. -/
theorem scheduledChain (before after : I → S → Prop) (hit : I → S → S → Prop)
    (limB : ∀ (i : I) (g : Set.Iio i → S), Monotone g →
      (∀ j, after j.val (g j)) → ∃ b, before i b ∧ ∀ j, g j ≤ b)
    (step : ∀ (i : I) (b : S), before i b → ∃ s, b ≤ s ∧ after i s ∧ hit i b s) :
    ∃ b a : I → S, Monotone a ∧ ∀ i, (∀ j < i, a j ≤ b i) ∧
      b i ≤ a i ∧ before i (b i) ∧ after i (a i) ∧ hit i (b i) (a i) := by
  classical
  -- Define a total step for well-founded recursion. A defective history
  -- contains an earlier state, which gives a harmless fallback value.
  have chooseStep (i : I) (g : Set.Iio i → S) :
      ∃ p : S × S, Monotone g → (∀ j, after j.val (g j)) →
        (∀ j, g j ≤ p.1) ∧ p.1 ≤ p.2 ∧ before i p.1 ∧ after i p.2 ∧ hit i p.1 p.2 := by
    by_cases h : Monotone g ∧ ∀ j, after j.val (g j)
    · obtain ⟨b, hb, bound⟩ := limB i g h.1 h.2
      obtain ⟨a, le, ha, ok⟩ := step i b hb
      exact ⟨(b, a), fun _ _ => ⟨bound, le, hb, ha, ok⟩⟩
    · have existsPrev : Nonempty (Set.Iio i) := by
        by_contra hn
        have _ := not_nonempty_iff.mp hn
        exact h ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩
      exact ⟨(g existsPrev.some, g existsPrev.some), fun m a => (h ⟨m, a⟩).elim⟩
  let F (i : I) (prev : ∀ j, j < i → S × S) : S × S :=
    (chooseStep i fun j => (prev j.val j.property).2).choose
  let p : I → S × S := wellFounded_lt.fix (C := fun _ => S × S) F
  have eq (i : I) : p i = (chooseStep i fun j => (p j.val).2).choose :=
    wellFounded_lt.fix_eq (C := fun _ => S × S) F i
  have valid (i : I) : (∀ j < i, (p j).2 ≤ (p i).1) ∧
      (p i).1 ≤ (p i).2 ∧ before i (p i).1 ∧ after i (p i).2 ∧ hit i (p i).1 (p i).2 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have good := (chooseStep i fun j => (p j.val).2).choose_spec
      rw [← eq i] at good
      have mono : Monotone (fun j : Set.Iio i => (p j.val).2) := by
        intro x y he
        rcases lt_or_eq_of_le (show x.val ≤ y.val from he) with lt | eq
        · have h := ih y.val y.property
          exact (h.1 x.val lt).trans h.2.1
        · exact (congrArg (fun j => (p j).2) eq).le
      have hp := good mono (fun j => (ih j.val j.property).2.2.2.1)
      exact ⟨fun j hj => hp.1 ⟨j, hj⟩, hp.2⟩
  refine ⟨fun i => (p i).1, fun i => (p i).2, ?_, valid⟩
  intro i j hij
  rcases lt_or_eq_of_le hij with lt | rfl
  · exact ((valid j).1 i lt).trans (valid j).2.1
  · exact le_rfl

/-- A single upper state contains all the scheduled steps. -/
theorem scheduled (before after : I → S → Prop) (hit : I → S → S → Prop)
    (limB : ∀ (i : I) (g : Set.Iio i → S), Monotone g →
      (∀ j, after j.val (g j)) → ∃ b, before i b ∧ ∀ j, g j ≤ b)
    (supB : ∀ g : I → S, Monotone g → ∃ s, ∀ i, g i ≤ s)
    (step : ∀ (i : I) (b : S), before i b → ∃ s, b ≤ s ∧ after i s ∧ hit i b s) :
    ∃ s : S, ∀ i, ∃ b a : S, b ≤ a ∧ a ≤ s ∧ before i b ∧ after i a ∧ hit i b a := by
  obtain ⟨b, a, mono, done⟩ := scheduledChain before after hit limB step
  obtain ⟨s, hs⟩ := supB a mono
  exact ⟨s, fun i => ⟨b i, a i, (done i).2.1, hs i, (done i).2.2⟩⟩

end Halving.Diagrams
