/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
One condition certifies positive tests and rules out all unwanted representation tests. -/

import Halving.CopyingConditions

/-!
# A single condition certifying a table of tests

There can be uncountably many failed tests of representation. Decide their
*disjunction* at once. A prescribed countable list suffices on the positive
side. All the density statements here use actual countable conditions.
-/

namespace Halving.Copying

universe u v w z

variable {Z : Type z}

section Order

variable {P : Type w} [PartialOrder P] (T : Z → P → Prop)

/-- A positive test holds in a filter when a member witnesses it. -/
def observed (F : Order.Ideal (OrderDual P)) : Set Z :=
  {z | ∃ d : P, d ∈ F ∧ T z d}

/-- Either this condition witnesses every positive answer and rules out
every negative answer, or it certifies a discrepancy. -/
def testSet (Y : Set Z) : Set P :=
  {p | ((∀ z ∈ Y, T z p) ∧ (∀ z ∉ Y, ∀ q ≤ p, ¬ T z q)) ∨
       (∃ z ∈ Y, ∀ q ≤ p, ¬ T z q) ∨ (∃ z ∉ Y, T z p)}

variable {Y : Set Z} {F : Order.Ideal (OrderDual P)}

/-- The hit cannot be a discrepancy when the observed list is Y. -/
theorem certifies {p : P} (hY : observed T F = Y) (hp : p ∈ F)
    (hd : p ∈ testSet T Y) (mono : ∀ z, ∀ {p q}, q ≤ p → T z p → T z q) :
    (∀ z ∈ Y, T z p) ∧ (∀ z ∉ Y, ∀ q ≤ p, ¬ T z q) := by
  rcases hd with h | ⟨z, hz, hn⟩ | ⟨z, hn, ht⟩
  · exact h
  · obtain ⟨q, hq, h⟩ : z ∈ observed T F := hY.symm ▸ hz
    obtain ⟨r, _, hrp, hrq⟩ := F.directed p hp q hq
    exact (hn r hrp (mono z hrq h)).elim
  · exact (hn (hY ▸ (show z ∈ observed T F from ⟨p,hp,ht⟩))).elim

/-- The witness remains valid in every filter that contains it, even if
that filter is not generic. -/
theorem one_witness (mono : ∀ z, ∀ {p q}, q ≤ p → T z p → T z q)
    (hY : observed T F = Y) (met : ∃ d : P, d ∈ F ∧ d ∈ testSet T Y) :
    ∃ d : P, d ∈ F ∧ ∀ F' : Order.Ideal (OrderDual P), d ∈ F' → observed T F' = Y := by
  obtain ⟨p,hp,hd⟩ := met
  obtain ⟨yes,no⟩ := certifies T hY hp hd mono
  refine ⟨p,hp,fun F' hf ↦ Set.ext ?_⟩
  intro z
  constructor
  · rintro ⟨q,hq,h⟩
    by_contra hn
    obtain ⟨r,_,hrp,hrq⟩ := F'.directed p hf q hq
    exact no z hn r hrp (mono z hrq h)
  · exact fun hz ↦ ⟨p,hf,yes z hz⟩

end Order

section Conditions

variable {ι : Type u} {Val : ι → Type v} (T : Z → PartialAssignment Val → Prop)
  {Y : Set Z}

/-- Build a decreasing sequence meeting a given list of positive demands,
then pass to its lower bound. -/
private theorem all_positive
    (mono : ∀ z, ∀ {p q}, q ≤ p → T z p → T z q)
    (small : Y.Countable) (p : PartialAssignment Val)
    (dense : ∀ z ∈ Y, ∀ q ≤ p, ∃ d ≤ q, T z d) :
    ∃ d ≤ p, ∀ z ∈ Y, T z d := by
  rcases Y.eq_empty_or_nonempty with rfl | h
  · exact ⟨p,le_rfl,by simp⟩
  obtain ⟨f,hf⟩ := small.exists_eq_range h
  have step (n : ℕ) (q : Set.Iic p) : ∃ d : Set.Iic p, d ≤ q ∧ T (f n) d.val := by
    obtain ⟨d,hd,ht⟩ := dense (f n) (by rw [hf]; exact ⟨n,rfl⟩) q.val q.property
    exact ⟨⟨d,hd.trans q.property⟩,hd,ht⟩
  choose next lt hit using step
  let seq : ℕ → Set.Iic p := Nat.rec (motive := fun _ ↦ Set.Iic p) ⟨p,show p ≤ p from le_rfl⟩ next
  have anti : Antitone (fun n ↦ (seq n).val) :=
    antitone_nat_of_succ_le fun n ↦ lt n (seq n)
  obtain ⟨d, lower⟩ := PartialAssignment.countably_closed _ anti
  refine ⟨d,lower 0,?_⟩
  intro z hz
  rw [hf] at hz
  obtain ⟨n, rfl⟩ := hz
  exact mono _ (lower (n+1)) (hit n (seq n))

/-- Density of the single required decision, no matter how many negative
answers the ground list prescribes. -/
theorem testSet_dense
    (mono : ∀ z, ∀ {p q}, q ≤ p → T z p → T z q)
    (small : Y.Countable) :
    ∀ p, ∃ q, q ≤ p ∧ q ∈ testSet T Y := by
  intro p
  by_cases bad : ∃ z ∉ Y, ∃ q ≤ p, T z q
  · obtain ⟨z,hz,q,hq,ht⟩ := bad
    exact ⟨q,hq,Or.inr (Or.inr ⟨z,hz,ht⟩)⟩
  by_cases done : ∃ z ∈ Y, ∃ q ≤ p, ∀ d ≤ q, ¬ T z d
  · obtain ⟨z,hz,q,hq,hn⟩ := done
    exact ⟨q,hq,Or.inr (Or.inl ⟨z,hz,hn⟩)⟩
  have dense : ∀ z ∈ Y, ∀ q ≤ p, ∃ d ≤ q, T z d := by
    intro z hz q hq
    by_contra h
    exact done ⟨z,hz,q,hq,fun d hd ht ↦ h ⟨d,hd,ht⟩⟩
  obtain ⟨q,hq,ht⟩ := all_positive T mono small p dense
  exact ⟨q,hq,Or.inl ⟨ht,fun z hz d hd h ↦ bad ⟨z,hz,d,hd.trans hq,h⟩⟩⟩

end Conditions
end Halving.Copying
