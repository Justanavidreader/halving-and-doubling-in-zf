/- Paper reference: Halving-and-doubling.latex, Theorem 1 and §8.
Syntactic nonprovability of the implication and existence of a countable
first-order model of the full theory follow from the consistency results. -/

import Halving.CH
import OAI.SetTheory.PartitionConsistency.Logic.Completeness

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage

namespace Halving.Model

/-- ZF has no derivation of the implication from universal labelled halving
   to universal doubling, with any finite number of free variables allowed
   in the proof. -/
theorem not_provable (n : ℕ) :
    ¬ Derives (ZF.at n)
      (Formula.rename Fin.elim0 (universalHalving.imp universalDoubling)) := by
  intro derivation
  let T := separationTheory.at n
  have inclusion : ZF.at n ⊆ T := by
    rintro φ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, Or.inl hψ, rfl⟩
  have halving : Derives T (Formula.rename Fin.elim0 universalHalving) :=
    .hyp ⟨universalHalving, Or.inr (Or.inl rfl), rfl⟩
  have failure : Derives T (Formula.rename Fin.elim0 universalDoubling).neg :=
    .hyp ⟨universalDoubling.neg, Or.inr (Or.inr rfl), rfl⟩
  exact separation n (.impE failure (.impE (.weaken inclusion derivation) halving))

/-- There is a countable first-order membership structure satisfying ZF,
   CH, universal labelled halving, and failure of universal doubling.
   The model is given by the completeness theorem from syntactic consistency. -/
theorem exists_countable_model :
    ∃ M : Type, Nonempty M ∧ Countable M ∧ ∃ E : M → M → Prop, Models E fullTheory :=
  Completeness.exists_countable_model full_consistency

end Halving.Model
