/- Paper reference: Halving-and-doubling.latex, §3.
This auxiliary construction makes a two-valued test undecided below every member of an
actual filter. -/

import Halving.SupportSum
import Halving.LocalityGeometry

/-!
# Two outcomes undecided by an actual first-coordinate filter

The label of one site or marker has uncountably many bit positions.
Complete all bits specified by a filter. In a sequence of pairs of
positions of length ω₁ consider the first pair whose first bit disagrees
with the completion. Its second bit gives a two-valued test. The test can
be decided densely, but both outcomes remain possible below every member
of the chosen filter.
-/

namespace Halving.Support
namespace Split

open OAI.PartitionConsistency.ForcingQuotient
open Cardinal Ordinal
noncomputable section
universe u

abbrev Stage : Type u := (ω₁).ToType

private theorem stage_size : #Stage.{u} = ℵ₁ := by
  rw [Stage, mk_toType, card_omega]

private theorem stage_countable (a : Stage.{u}) : (Set.Iio a).Countable := by
  have hlt := @typein_lt_type Stage.{u} (· < ·) isWellOrder_lt a
  have hcard := lt_aleph_one_iff.mp (Cardinal.lt_ord.mp
    (hlt.trans_eq ((type_toType _).trans (ord_aleph _).symm)))
  rw [card_typein] at hcard
  exact mk_le_aleph0_iff.mp hcard

private theorem pairs (B : Type u) [Uncountable B] : Nonempty (Stage.{u} × Bool ↪ B) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_prod, stage_size, mk_bool, Cardinal.lift_uzero, Cardinal.lift_two]
  have ht : (2 : Cardinal.{u}) ≤ ℵ₀ := by simp
  rw [mul_eq_left (aleph0_le_aleph _) (ht.trans (aleph0_le_aleph _)) (by simp)]
  exact aleph_one_le_iff.mpr aleph0_lt_mk

variable {K : Type u} (e : Stage.{u} × Bool ↪ K) (z : K → Bool)
abbrev BitCondition (K : Type u) := PartialAssignment (fun _ : K => Bool)

def keys (a : Stage.{u}) : Set K :=
  insert (e (a,true)) (insert (e (a,false)) ((fun i => e (i,false)) '' Set.Iio a))

theorem keys_countable (a : Stage.{u}) : (keys e a).Countable :=
  (((stage_countable a).image _).insert _).insert _

def answer (a : Stage.{u}) (side : Bool) (j : K) : Bool := by
  classical
  exact if j = e (a,true) then side else if j = e (a,false) then !(z j) else z j

def guard (a : Stage.{u}) (side : Bool) : BitCondition K := by
  classical
  refine ⟨fun j => if j ∈ keys e a then some (answer e z a side j) else none,
    (keys_countable e a).mono ?_⟩
  intro j hj
  by_contra hn
  exact hj (ite_eq_right hn)

theorem val_guard {a : Stage.{u}} {side : Bool} {j : K} (hj : j ∈ keys e a) :
    (guard e z a side).val j = some (answer e z a side j) := by
  simp [guard, hj]

theorem dom_guard (a : Stage.{u}) (side : Bool) :
    (guard e z a side).dom = keys e a := by
  ext j; by_cases hj : j ∈ keys e a <;> simp [guard, hj]

@[simp] theorem guard_signal (a : Stage.{u}) (side : Bool) :
    (guard e z a side).val (e (a,false)) = some (!(z (e (a,false)))) := by
  rw [val_guard _ _ (by simp [keys])]
  simp [answer, e.injective.eq_iff]

@[simp] theorem guard_side (a : Stage.{u}) (side : Bool) :
    (guard e z a side).val (e (a,true)) = some side := by
  rw [val_guard _ _ (by simp [keys])]
  simp [answer]

theorem guard_earlier {b a : Stage.{u}} (hba : b < a) (side : Bool) :
    (guard e z a side).val (e (b,false)) = some (z (e (b,false))) := by
  have hmem : e (b,false) ∈ keys e a := Or.inr (Or.inr ⟨b,hba,rfl⟩)
  rw [val_guard _ _ hmem]
  simp [answer, e.injective.eq_iff, hba.ne]

theorem guard_unique {a b : Stage.{u}} {s t : Bool} (p : BitCondition K)
    (ha : p ≤ guard e z a s) (hb : p ≤ guard e z b t) : s = t := by
  rcases lt_trichotomy a b with h|rfl|h
  · have he := (ha _ _ (guard_signal e z a s)).symm.trans (hb _ _ (guard_earlier e z h t))
    simpa using Option.some.inj he
  · exact Option.some.inj ((ha _ _ (guard_side e z a s)).symm.trans
      (hb _ _ (guard_side e z a t)))
  · have he := (hb _ _ (guard_signal e z b t)).symm.trans (ha _ _ (guard_earlier e z h s))
    simpa using Option.some.inj he

private theorem compatible_guard (p : BitCondition K) (a : Stage.{u}) (s : Bool)
    (he : ∀ b, b < a → ∀ x, p.val (e (b,false)) = some x → x = z (e (b,false)))
    (ha : ∀ x, p.val (e (a,false)) = some x → x = !(z (e (a,false))))
    (hs : ∀ x, p.val (e (a,true)) = some x → x = s) :
    p.Compatible (guard e z a s) := by
  apply (PartialAssignment.compatible_iff _ _).mpr
  rintro i ⟨hp,hg⟩
  rw [dom_guard] at hg
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hp
  rw [hx]
  rcases hg with rfl | rfl | ⟨b,ba,rfl⟩
  · rw [guard_side, hs _ hx]
  · rw [guard_signal, ha _ hx]
  · rw [guard_earlier _ _ ba, he b ba _ hx]

/-- Two disjoint positions are available beyond the domain of any
single condition. -/
private theorem fresh (p : BitCondition K) :
    ∃ a : Stage.{u}, p.val (e (a,false)) = none ∧ p.val (e (a,true)) = none := by
  let : Uncountable Stage.{u} := aleph0_lt_mk_iff.mp (by rw [stage_size]; exact aleph0_lt_aleph_one)
  have hc (s : Bool) : ((fun b => e (b,s)) ⁻¹' p.dom).Countable :=
    p.countable_dom.preimage (fun _ _ h => (Prod.mk.inj (e.injective h)).1)
  have hd := (hc false).union (hc true)
  obtain ⟨a,ha⟩ := (Set.ne_univ_iff_exists_notMem
    (((fun b => e (b,false)) ⁻¹' p.dom) ∪ ((fun b => e (b,true)) ⁻¹' p.dom))).mp
    (fun h => Set.not_countable_univ (h ▸ hd))
  exact ⟨a, by_contra (fun he => ha (Or.inl he)), by_contra (fun he => ha (Or.inr he))⟩

theorem compatible_both (p : BitCondition K)
    (hz : ∀ j x, p.val j = some x → x = z j) (side : Bool) :
    ∃ a, p.Compatible (guard e z a side) := by
  obtain ⟨a,h1,h2⟩ := fresh e p
  exact ⟨a, compatible_guard e z p a side (fun _ _ => hz _) (by simp [h1]) (by simp [h2])⟩

theorem dense (p : BitCondition K) : ∃ a s, p.Compatible (guard e z a s) := by
  let bad : Set Stage.{u} := {a | p.val (e (a,false)) = some (!(z (e (a,false))))}
  by_cases hb : bad.Nonempty
  · obtain ⟨a,ha,hmin⟩ := (IsWellOrder.wf (α := Stage.{u}) (r := (· < ·))).has_min bad hb
    refine ⟨a, (p.val (e (a,true))).getD false, compatible_guard e z p _ _ ?_ ?_ ?_⟩
    · intro b hba x hx
      by_contra hn
      refine hmin b ?_ hba
      exact hx.trans (congrArg some (by cases x <;> cases h : z (e (b,false)) <;> simp_all))
    · exact fun _ hx => Option.some.inj (hx.symm.trans ha)
    · intro x hx; simp [hx]
  · obtain ⟨a,h1,h2⟩ := fresh e p
    refine ⟨a,false, compatible_guard e z p _ _ ?_ (by simp [h1]) (by simp [h2])⟩
    intro b _ x hx
    by_contra hn
    apply hb
    refine ⟨b, hx.trans (congrArg some ?_)⟩
    cases x <;> cases h : z (e (b,false)) <;> simp_all


section Label

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ}

/-- An actual filter of data conditions has a simultaneous completion of
all its specified bits. -/
private theorem complete_bits (F : GenericFilter (SumData h t B)) :
    ∃ z : (I ⊕ S) × B → Bool, ∀ p : SumData h t B, p ∈ F →
      ∀ j x, (splitData h t B p).1.val j = some x → x = z j := by
  classical
  let z (j : (I ⊕ S) × B) : Bool := decide (∃ p : SumData h t B, p ∈ F ∧
    (splitData h t B p).1.val j = some true)
  refine ⟨z, ?_⟩
  intro p hp j x hx
  cases x with
  | true => exact (decide_eq_true ⟨p,hp,hx⟩).symm
  | false =>
    apply Eq.symm
    apply decide_eq_false
    rintro ⟨q,hq,he⟩
    obtain ⟨r,hrp,hrq⟩ := compatible_of_mem F hp hq
    have hr := ((splitData h t B).monotone hrp).1 j _ hx
    have hs := ((splitData h t B).monotone hrq).1 j _ he
    exact Bool.noConfusion (Option.some.inj (hr.symm.trans hs))

/-- The disjoint activations used for mixing. Every member of the
original filter has refinements of both colours. -/
structure Test (F : GenericFilter (SumData h t B)) (l : I ⊕ S) where
  cond : Stage.{u} × Bool → SumData h t B
  fixed : ∀ g : Motion h t, g.labels l = l → ∀ j, Motion.sumAction h t B g (cond j) = cond j
  unique : ∀ i j p, p ≤ cond i → p ≤ cond j → i.2 = j.2
  dense : ∀ p, ∃ j, ∃ q, q ≤ p ∧ q ≤ cond j
  both : ∀ p : SumData h t B, p ∈ F → ∀ s : Bool, ∃ a, ∃ q, q ≤ p ∧ q ≤ cond (a,s)

private theorem compatible_lift {p : SumData h t B} {q : Bits I S B}
    (hc : (splitData h t B p).1.Compatible q) :
    ∃ w, w ≤ p ∧ w ≤ (splitData h t B).symm (q,⊤) := by
  obtain ⟨r,hr,hrq⟩ := hc
  let e := splitData h t B
  refine ⟨e.symm (r,(e p).2), ?_, e.symm.monotone ⟨hrq,le_top⟩⟩
  exact (e.symm.monotone (show (r,(e p).2) ≤ e p from ⟨hr,le_rfl⟩)).trans_eq
    (e.symm_apply_apply p)

theorem exists_test [Uncountable B] (F : GenericFilter (SumData h t B)) (l : I ⊕ S) :
    Nonempty (Test F l) := by
  obtain ⟨e⟩ := pairs B
  let f : Stage.{u} × Bool ↪ (I ⊕ S) × B :=
    ⟨fun j => (l, e j), fun _ _ h => e.injective (congrArg Prod.snd h)⟩
  obtain ⟨z,hz⟩ := complete_bits F
  let c (j : Stage.{u} × Bool) : SumData h t B :=
    (splitData h t B).symm (guard f z j.1 j.2, ⊤)
  refine ⟨⟨c, ?_, ?_, ?_, ?_⟩⟩
  · intro g hl j
    apply (splitData h t B).injective
    unfold c
    rw [Motion.splitData_sumAction, Motion.dataAction_apply, OrderIso.apply_symm_apply]
    apply Prod.ext
    · apply PartialAssignment.ext
      rintro ⟨m,b⟩
      have hfix (k) (hk : (k,b) ∉ keys f j.1) :
          (guard f z j.1 j.2).val (k,b) = none := by
        have he := dom_guard f z j.1 j.2
        by_contra hn
        exact hk (he ▸ (show (k,b) ∈ (guard f z j.1 j.2).dom from hn))
      change (g.moveBits B (guard f z j.1 j.2)).val (m,b) = _
      rw [Motion.moveBits_val]
      by_cases hm : m = l
      · subst m; rw [g.labels.symm_apply_eq.mpr hl.symm]
      · have notKey (k) (hk : k ≠ l) : (k,b) ∉ keys f j.1 := by
          rintro (he|he|⟨a,_,he⟩)
          · exact hk (congrArg Prod.fst he)
          · exact hk (congrArg Prod.fst he)
          · exact hk (congrArg Prod.fst he.symm)
        have hn : g.labels.symm m ≠ l := fun he => hm ((g.labels.symm_apply_eq.mp he).trans hl)
        exact (hfix _ (notKey _ hn)).trans (hfix _ (notKey _ hm)).symm
    · exact OrderIso.map_top _
  · intro i j p hi hj
    have h1 := (splitData h t B).monotone hi
    have h2 := (splitData h t B).monotone hj
    unfold c at h1 h2
    rw [OrderIso.apply_symm_apply] at h1 h2
    exact guard_unique _ _ _ h1.1 h2.1
  · intro p
    obtain ⟨a,s,hc⟩ := dense f z (splitData h t B p).1
    exact ⟨(a,s),compatible_lift hc⟩
  · intro p hp s
    obtain ⟨a,hc⟩ := compatible_both f z (splitData h t B p).1 (hz _ hp) s
    exact ⟨a,compatible_lift hc⟩

end Label
end
end Split
end Halving.Support
