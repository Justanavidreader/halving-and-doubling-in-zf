/- Paper reference: Halving-and-doubling.latex, §3.
Dense sets produce arbitrarily many compatible independent hits. -/

import Halving.CopyingConditions

/-!
# Independent conditions

For each natural number n we give an explicit dense set requiring n different
hits or incompatibility with the common root. This avoids choosing a partition
of the index set into uncountable parts. The filters used below are order
ideals for the opposite order, as in the forcing quotient construction.
-/

namespace Halving.Copying

universe u v w

open PartialAssignment

variable {ι : Type u} {Val : ι → Type v} {A : Type w}

/-- Countable conditions agreeing on the root, with pairwise disjoint domains
outside it. The indexing counts placements, even when two conditions coincide. -/
structure Independent (J : Set ι) (root : PartialAssignment Val)
    (d : A → PartialAssignment Val) : Prop where
  common : ∀ a, (d a).restrict J = root
  separate : Pairwise fun a b ↦ Disjoint ((d a).dom \ J) ((d b).dom \ J)

/-- A specified collection of data meets a dense set. -/
abbrev HitFilter (Val : ι → Type v) := Order.Ideal (OrderDual (PartialAssignment Val))

/-- The dense requirements are indexed by natural numbers, not by the
uncountable set of possible placements. -/
def hitSet (root : PartialAssignment Val) (d : A → PartialAssignment Val) (n : ℕ) :
    Set (PartialAssignment Val) :=
  {p | ¬ p.Compatible root ∨ ∃ s : Finset A, s.card = n ∧ ∀ a ∈ s, p ≤ d a}

def Meets (F : HitFilter Val) (root : PartialAssignment Val) (d : A → PartialAssignment Val) :
    Prop :=
  ∀ n, ∃ p : PartialAssignment Val, p ∈ F ∧ p ∈ hitSet root d n

namespace Independent

variable {J : Set ι} {root : PartialAssignment Val} {d : A → PartialAssignment Val}

/-- At most countably many copies meet a given condition away from the root. -/
theorem countable_obstructions (hd : Independent J root d) (p : PartialAssignment Val) :
    Set.Countable {a | ((d a).dom \ J ∩ p.dom).Nonempty} := by
  exact Set.countable_ofPred_nonempty_of_disjoint
    (f := fun a ↦ ((d a).dom \ J) ∩ p.dom)
    (fun _ _ h ↦ (hd.separate h).mono Set.inter_subset_left Set.inter_subset_left)
    (fun _ ↦ Set.inter_subset_right) p.countable_dom

variable [Uncountable A]

/-- Extend a condition below the root to include one further witness. -/
theorem fresh (hd : Independent J root d) {p : PartialAssignment Val}
    (hp : p ≤ root) {excluded : Set A} (he : excluded.Countable) :
    ∃ a ∉ excluded, ∃ q, q ≤ p ∧ q ≤ d a := by
  have hc := (hd.countable_obstructions p).union he
  have hn : {a | (((d a).dom \ J) ∩ p.dom).Nonempty} ∪ excluded ≠ Set.univ :=
    fun h ↦ Set.not_countable_univ (h ▸ hc)
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  refine ⟨a, fun h ↦ ha (Or.inr h), (compatible_iff p (d a)).mpr ?_⟩
  intro i hi
  have hJ : i ∈ J := by
    by_contra h
    exact ha (Or.inl ⟨i, ⟨hi.2, h⟩, hi.1⟩)
  have hr : p ≤ (d a).restrict J := (hd.common a).symm ▸ hp
  have hi' : i ∈ ((d a).restrict J).dom := by
    rw [dom_restrict]
    exact ⟨hi.2, hJ⟩
  exact (agrees hr hi').trans ((d a).restrict_val_of_mem hJ)

/-- Arbitrarily many hits can be arranged by a single stronger condition. -/
theorem extend (hd : Independent J root d) {p : PartialAssignment Val} (hp : p ≤ root)
    (n : ℕ) : ∃ q ≤ p, ∃ s : Finset A, s.card = n ∧ ∀ a ∈ s, q ≤ d a := by
  classical
  induction n with
  | zero => exact ⟨p, le_rfl, ∅, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, s, hs, ht⟩ := ih
    obtain ⟨a, ha, r, hr, hrd⟩ := hd.fresh (hq.trans hp) s.countable_toSet
    refine ⟨r, hr.trans hq, insert a s, (Finset.card_insert_of_notMem ha).trans ?_, ?_⟩
    · exact congrArg Nat.succ hs
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hrd
      · exact hr.trans (ht b hb)

/-- In the orientation with stronger conditions smaller. -/
theorem dense (hd : Independent J root d) (n : ℕ) :
    ∀ p, ∃ q, q ≤ p ∧ q ∈ hitSet root d n := by
  intro p
  by_cases h : p.Compatible root
  · obtain ⟨q, hq, hroot⟩ := h
    obtain ⟨r, hr, hs⟩ := hd.extend hroot n
    exact ⟨r, hr.trans hq, Or.inr hs⟩
  · exact ⟨p, le_rfl, Or.inl h⟩

/-- Nonvacuity of the countable family of dense requirements, even through
a preassigned condition. This is not a genericity assertion for arbitrary
ground dense sets. -/
theorem exists_filter (hd : Independent J root d) (p : PartialAssignment Val) :
    ∃ F : HitFilter Val, p ∈ F ∧ Meets F root d := by
  let D : ℕ → Order.Cofinal (OrderDual (PartialAssignment Val)) :=
    fun n ↦ ⟨hitSet root d n, fun q ↦ by
      obtain ⟨r, hr, hm⟩ := hd.dense n q
      exact ⟨r, hm, hr⟩⟩
  refine ⟨Order.idealOfCofinals (P := OrderDual (PartialAssignment Val)) p D,
    Order.mem_idealOfCofinals (P := OrderDual (PartialAssignment Val)) p D, ?_⟩
  intro n
  obtain ⟨q, hq, hF⟩ :=
    Order.cofinal_meets_idealOfCofinals (P := OrderDual (PartialAssignment Val)) p D n
  exact ⟨q, hF, hq⟩

end Independent

/-- Meeting the displayed ground dense sets forces infinitely many distinct
indices of hits. Particular copies were not fixed in advance. -/
theorem Meets.infinite {F : HitFilter Val} {root : PartialAssignment Val}
    {d : A → PartialAssignment Val} (hF : Meets F root d) (hr : root ∈ F) :
    Set.Infinite {a | d a ∈ F} := by
  classical
  intro hfin
  obtain ⟨p, hp, hn | ⟨s, hs, hds⟩⟩ := hF (hfin.toFinset.card + 1)
  · obtain ⟨q, _, hqp, hqr⟩ := F.directed p hp root hr
    exact hn ⟨q, hqp, hqr⟩
  · have hsub : s ⊆ hfin.toFinset := by
      intro a ha
      exact hfin.mem_toFinset.mpr (F.lower (hds a ha) hp)
    have hle := Finset.card_le_card hsub
    rw [hs] at hle
    exact (Nat.not_succ_le_self _) hle

end Halving.Copying
