/- Paper reference: Halving-and-doubling.latex, §6, (5).
The stabilizer of a name can be fixed by one stronger condition using its countably many
exceptional rotations. -/

import Halving.LocalityCopy

/-! Simultaneous, persistent decisions of a name's rotation stabilizer,
without choosing a first-stage generic filter. -/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Codes Halving.Copying

namespace Halving.Locality

noncomputable section
universe u v w

/-- Countable closure simultaneously decides any countable family of
monotone tests, with the negative answer stable under all refinements. -/
theorem decide_countable {J : Type v} [Countable J] {ι : Type u} {Val : ι → Type w}
    (T : J → PartialAssignment Val → Prop)
    (mono : ∀ j, ∀ {p q}, q ≤ p → T j p → T j q)
    (p : PartialAssignment Val) :
    ∃ q ≤ p, ∀ j, T j q ∨ ∀ e ≤ q, ¬ T j e := by
  classical
  by_cases empty : IsEmpty J
  · let _ := empty
    exact ⟨p, le_rfl, fun j => isEmptyElim j⟩
  let _ : Nonempty J := not_isEmpty_iff.mp empty
  obtain ⟨f, hf⟩ := (Set.to_countable (Set.univ : Set J)).exists_eq_range Set.univ_nonempty
  have step (n : ℕ) (a : Set.Iic p) : ∃ b : Set.Iic p,
      b ≤ a ∧ (T (f n) b.val ∨ ∀ e ≤ b.val, ¬ T (f n) e) := by
    by_cases h : ∃ b ≤ a.val, T (f n) b
    · obtain ⟨b,hb,ht⟩ := h
      exact ⟨⟨b,hb.trans a.property⟩,hb,Or.inl ht⟩
    · exact ⟨a,le_rfl,Or.inr (fun e he ht => h ⟨e,he,ht⟩)⟩
  choose next hn hd using step
  let seq : ℕ → Set.Iic p := Nat.rec (motive := fun _ => Set.Iic p) ⟨p, show p ≤ p from le_rfl⟩ next
  have anti : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le fun n => hn n (seq n)
  obtain ⟨q,hq⟩ := PartialAssignment.countably_closed _ anti
  refine ⟨q,hq 0,?_⟩
  intro j
  have hj : j ∈ Set.range f := hf ▸ Set.mem_univ j
  obtain ⟨n,rfl⟩ := hj
  rcases hd n (seq n) with ht | ht
  · exact Or.inl (mono _ (hq (n+1)) ht)
  · exact Or.inr (fun e he => ht e (he.trans (hq (n+1))))

variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] {d : Motion h t →* (D ≃o D)}

/-- The same data condition decides all rotations of the literal name.
The second alternative excludes equality after any data refinement. -/
theorem decide_rotation_stabilizer
    (σ : (system (Motion.sumProductAction B d)).Name) (r : D)
    (p : SumData h t B) :
    ∃ q ≤ p, ∀ a : Rotation h,
      (system (Motion.sumProductAction B d)).atomic.EqF (q,r) (a +ᵥ σ) σ ∨
      ∀ e ≤ q, ¬ (system (Motion.sumProductAction B d)).atomic.EqF (e,r) (a +ᵥ σ) σ := by
  let Sys := system (Motion.sumProductAction B d)
  let T : RestrictedRotations σ → SumData h t B → Prop :=
    fun a q => Sys.atomic.EqF (q,r) (partners σ a) σ
  let _ := restricted_countable σ
  obtain ⟨q,hq,dec⟩ := decide_countable T
    (fun _ {a b} he ht => Sys.atomic.eq_mono (show (b,r) ≤ (a,r) from ⟨he,le_rfl⟩) ht) p
  refine ⟨q,hq,?_⟩
  intro a
  obtain ⟨b,hb⟩ := partners_cover σ a
  rcases dec b with yes | no
  · exact Or.inl (hb ▸ yes)
  · right
    intro e he ht
    apply no e he
    change Sys.atomic.EqF (e,r) (partners σ b) σ
    rw [hb]
    exact ht

/-- Once all rotations have been decided, their truth values are unchanged
at every stronger data condition. -/
theorem rotation_decisions_persist
    (σ : (system (Motion.sumProductAction B d)).Name) (r : D)
    {p q : SumData h t B} (hq : q ≤ p)
    (dec : ∀ a : Rotation h,
      (system (Motion.sumProductAction B d)).atomic.EqF (p,r) (a +ᵥ σ) σ ∨
      ∀ e ≤ p, ¬ (system (Motion.sumProductAction B d)).atomic.EqF (e,r) (a +ᵥ σ) σ) :
    ∀ a : Rotation h,
      ((system (Motion.sumProductAction B d)).atomic.EqF (q,r) (a +ᵥ σ) σ ↔
       (system (Motion.sumProductAction B d)).atomic.EqF (p,r) (a +ᵥ σ) σ) := by
  intro a
  constructor
  · intro h
    rcases dec a with yes | no
    · exact yes
    · exact (no q hq h).elim
  · exact (system (Motion.sumProductAction B d)).atomic.eq_mono ⟨hq,le_rfl⟩

end
end Halving.Locality
