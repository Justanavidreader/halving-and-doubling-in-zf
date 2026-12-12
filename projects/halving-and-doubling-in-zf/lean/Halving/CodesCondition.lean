/- Paper reference: Halving-and-doubling.latex, §7.
Countably many readings can be fixed without assuming a generic completion. -/

import Halving.CodesConcrete
import Halving.SupportSum

/-!
# Countable decisions without a first-stage generic

A completion of an assignment is just a total function extending it.
It need not meet any dense sets. Every assignment has a completion,
completions restrict along strengthening, and all values used on a
countable set of coordinates can be fixed by one stronger assignment.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support Halving.PartialAssignment
open Ordinal Cardinal

noncomputable section

universe u

/-- Read the generic bit strings along a fixed copy of the countable ordinals. -/
theorem bit_index (B : Type*) [Uncountable B] : Nonempty (Cut ↪ B) := by
  rw [← Cardinal.lift_mk_le']
  simp only [Cut, Ordinal.cardinalMk_Iio]
  simp

theorem cut_uncountable : Uncountable Cut := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  simp [Cut, Ordinal.cardinalMk_Iio]

/-- Strengthen on a countable set using entries of any prescribed completion. -/
theorem lock {J : Type*} {V : J → Type*} (p : PartialAssignment V)
    {f : ∀ i, V i} (hf : p.Prescribes f) {U : Set J} (hu : U.Countable) :
    ∃ q ≤ p, ∀ f', q.Prescribes f' → ∀ i ∈ U, f' i = f i := by
  classical
  let q : PartialAssignment V := {
    val i := if i ∈ U then some (f i) else p.val i
    countable_dom := by
      apply (hu.union p.countable_dom).mono
      intro i hi
      by_cases h : i ∈ U
      · exact Or.inl h
      · exact Or.inr (by simpa only [Set.mem_ofPred_eq, ite_eq_right h] using hi) }
  refine ⟨q, ?_, ?_⟩
  · intro i b he
    by_cases hi : i ∈ U
    · simp only [q, ite_eq_left hi, hf i b he]
    · simp only [q, ite_eq_right hi, he]
  · intro f' hf' i hi
    exact hf' i _ (by simp only [q, ite_eq_left hi])

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ}

abbrev Labels (I S B : Type u) := I ⊕ S → B → Bool

def along (b : Cut ↪ B) (a : Labels I S B) : I ⊕ S → Cut → Bool :=
  fun l j => a l (b j)

structure Fills (p : SumData h t B) (a : Labels I S B) (f : Table h t) : Prop where
  bits : ∀ l j v, p.val (.inl (l,j)) = some v → a l j = v
  entry : ∀ i s v, p.val (.inr (i,s)) = some v → f i s = v

namespace Fills

variable {p q : SumData h t B} {a : Labels I S B} {f : Table h t}

theorem weaker (H : Fills p a f) (he : p ≤ q) : Fills q a f :=
  ⟨fun _ _ _ hv => H.bits _ _ _ (he _ _ hv), fun _ _ _ hv => H.entry _ _ _ (he _ _ hv)⟩

/-- A total completion exists even without any genericity hypothesis. -/
theorem exists_fill (p : SumData h t B) : ∃ a f, Fills p a f := by
  refine ⟨fun l j => (p.val (.inl (l,j))).getD false,
    fun i s => (p.val (.inr (i,s))).getD (0 : Entry h t i s), ?_, ?_⟩
  · intro l j v hv
    rw [hv]
    rfl
  · intro i s v hv
    rw [hv]
    rfl

/-- Make total strings distinct on a specified countable set of labels.
The fresh distinguishing positions are in the fixed copy of ω₁. -/
theorem distinct (p : SumData h t B) (b : Cut ↪ B)
    {U : Set (I ⊕ S)} (hu : U.Countable) :
    ∃ a f, Fills p a f ∧ Set.InjOn (along b a) U := by
  classical
  let used := b ⁻¹' (Prod.snd '' (splitData h t B p).1.dom)
  have count : used.Countable :=
    ((splitData h t B p).1.countable_dom.image Prod.snd).preimage b.injective
  have inf : usedᶜ.Infinite := by
    intro fin
    let := cut_uncountable
    exact Set.not_countable_univ (α := Cut) (by simpa using count.union fin.countable)
  let := inf.to_subtype
  let := hu.to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat U
  let k : U ↪ (usedᶜ : Set Cut) := (⟨n, hn⟩ : U ↪ ℕ).trans (Infinite.natEmbedding _)
  let a : Labels I S B := fun l j => (p.val (.inl (l,j))).getD
    (decide (∃ x : U, x.val = l ∧ b (k x).val = j))
  let f : Table h t := fun i s => (p.val (.inr (i,s))).getD (0 : Entry h t i s)
  have fresh (l : I ⊕ S) (x : U) : p.val (.inl (l,b (k x).val)) = none := by
    by_contra he
    exact (k x).property ⟨(l, b (k x).val), he, rfl⟩
  refine ⟨a, f, ⟨?_, ?_⟩, ?_⟩
  · intro l j v hv
    unfold a
    rw [hv]
    rfl
  · intro i s v hv
    unfold f
    rw [hv]
    rfl
  · intro l hl z hz eq
    let x : U := ⟨l, hl⟩
    have test := congrFun eq (k x).val
    simp only [along, a, fresh] at test
    change decide (∃ y : U, y.val = l ∧ b (k y).val = b (k x).val) =
      decide (∃ y : U, y.val = z ∧ b (k y).val = b (k x).val) at test
    rw [decide_eq_decide] at test
    obtain ⟨y, he, hb⟩ := test.mp (show ∃ y : U, y.val = l ∧ b (k y).val = b (k x).val
      from ⟨x, rfl, rfl⟩)
    exact (congrArg Subtype.val (k.injective (Subtype.ext (b.injective hb)))).symm.trans he

/-- Simultaneous decisions of the requested label and incidence coordinates. -/
theorem lock_both (H : Fills p a f) {U : Set ((I ⊕ S) × B)} {V : Set (I × S)}
    (hu : U.Countable) (hv : V.Countable) :
    ∃ q ≤ p, ∀ a' f', Fills q a' f' →
      (∀ l j, (l,j) ∈ U → a' l j = a l j) ∧ (∀ i s, (i,s) ∈ V → f' i s = f i s) := by
  have hb : (splitData h t B p).1.Prescribes (fun x => a x.1 x.2) :=
    fun x => H.bits x.1 x.2
  have he : (splitData h t B p).2.Prescribes (fun x => f x.1 x.2) :=
    fun x => H.entry x.1 x.2
  obtain ⟨q, hq, lq⟩ := lock _ hb hu
  obtain ⟨r, hr, lr⟩ := lock _ he hv
  let F := splitData h t B
  refine ⟨F.symm (q,r), F.symm_apply_le.mpr ⟨hq, hr⟩, ?_⟩
  intro a' f' H'
  have hb' : (F (F.symm (q,r))).1.Prescribes (fun x => a' x.1 x.2) :=
    fun x => H'.bits x.1 x.2
  have he' : (F (F.symm (q,r))).2.Prescribes (fun x => f' x.1 x.2) :=
    fun x => H'.entry x.1 x.2
  rw [F.apply_symm_apply] at hb' he'
  exact ⟨fun l j h' => lq _ hb' (l,j) h', fun i s h' => lr _ he' (i,s) h'⟩

/-- Relabelling and translating the partial assignment transports any completion. -/
theorem move (H : Fills p a f) (g : Motion h t) :
    Fills (Motion.sumAction h t B g p) (moveLabels g a) (moveTable g f) := by
  constructor
  · intro l j v hv
    obtain ⟨l, rfl⟩ := g.labels.surjective l
    rw [Motion.sumAction_bit] at hv
    rw [moveLabels_apply, H.bits _ _ _ hv]
  · intro i s v hv
    obtain ⟨i, rfl⟩ := g.permI.surjective i
    obtain ⟨s, rfl⟩ := g.permS.surjective s
    rw [Motion.sumAction_entry] at hv
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [moveTable_apply, H.entry _ _ _ hk]
    rfl

theorem pullback (g : Motion h t) (H : Fills (Motion.sumAction h t B g p) a f) :
    ∃ a' f', Fills p a' f' ∧ a = moveLabels g a' ∧ f = moveTable g f' := by
  have h' := H.move g⁻¹
  have hh : Motion.sumAction h t B g⁻¹ (Motion.sumAction h t B g p) = p := by
    change (Motion.sumAction h t B g⁻¹ * Motion.sumAction h t B g) p = p
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hh] at h'
  refine ⟨_, _, h', ?_, ?_⟩
  · funext l
    simp [moveLabels, Motion.inv_labels, Equiv.Perm.inv_def]
  · rw [← moveTable_mul, mul_inv_cancel, moveTable_one]

end Fills
end
end Halving.Codes
