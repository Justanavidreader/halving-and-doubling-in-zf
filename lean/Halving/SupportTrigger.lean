/- Paper reference: Halving-and-doubling.latex, §3.
A restricted incidence entry requires both endpoints, with only countably many active
sites. -/

import Halving.SupportSum
import Halving.LocalityGeometry

/-!
# Supports of the restricted forcing conditions

The marker and index endpoints are both required for a table entry to
survive the restriction. The set of sites actually used by such entries
is countable even when the diagram has uncountably many labels.
-/

namespace Halving.Support

open Halving.Cycles Halving.Locality
open scoped Cardinal
noncomputable section
universe u
variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ}

namespace Motion

theorem entry_eq_of_fixed (p : SumData h t B) {g : Motion h t} {i : I} {s : S}
    (hi : g.permI i = i) (hs : g.permS s = s)
    (hz : reduce (h i) (t s) (g.rot i) = 0) :
    (sumAction h t B g p).val (.inr (i,s)) = p.val (.inr (i,s)) := by
  have he : ∀ (j : I) (r : S) (e : min (h i) (t s) = min (h j) (t r)),
      j = i → r = s →
      (sumAction h t B g p).val (.inr (j,r)) =
        (p.val (.inr (i,s))).map (fun x => change e x + reduce _ _ (g.rot j)) →
      (sumAction h t B g p).val (.inr (i,s)) = p.val (.inr (i,s)) := by
    rintro j r e rfl rfl ha
    simp [hz] at ha
    exact ha
  exact he _ _ _ hi hs (sumAction_entry g p i s)

private theorem sumAction_le (p : SumData h t B) {g : Motion h t}
    (hb : ∀ l b, Sum.inl (l,b) ∈ p.dom → g.labels l = l)
    (he : ∀ i s, Sum.inr (i,s) ∈ p.dom →
      g.permI i = i ∧ g.permS s = s ∧ reduce (h i) (t s) (g.rot i) = 0) :
    sumAction h t B g p ≤ p := by
  rintro (⟨l,b⟩|⟨i,s⟩) x hx
  · have hel := sumAction_bit g p l b
    rw [hb l b (by simp [hx])] at hel
    exact hel.trans hx
  · obtain ⟨hi, hs, hz⟩ := he i s (by simp [hx])
    exact (entry_eq_of_fixed p hi hs hz).trans hx

/-- It suffices to fix the endpoints of every active coordinate and to
annihilate the reduction at each active table entry. -/
theorem sumAction_fixed (p : SumData h t B) {g : Motion h t}
    (hb : ∀ l b, Sum.inl (l,b) ∈ p.dom → g.labels l = l)
    (he : ∀ i s, Sum.inr (i,s) ∈ p.dom →
      g.permI i = i ∧ g.permS s = s ∧ reduce (h i) (t s) (g.rot i) = 0) :
    sumAction h t B g p = p := by
  refine le_antisymm (sumAction_le p hb he) ?_
  have hinv : sumAction h t B g⁻¹ p ≤ p := by
    apply sumAction_le
    · intro l b hl
      rw [inv_labels, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hb l b hl]
    · intro i s his
      obtain ⟨hi, hs, hz⟩ := he i s his
      have hz' : g.rot i + g⁻¹.rot i = 0 := by
        rw [← mul_rot_fixed _ _ hi, mul_inv_cancel, one_rot, DFinsupp.zero_apply]
      refine ⟨?_, ?_, ?_⟩
      · rw [inv_permI, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hi]
      · rw [inv_permS, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hs]
      · rw [eq_neg_of_add_eq_zero_right hz', map_neg, hz, neg_zero]
  have hle := (sumAction h t B g).monotone hinv
  change sumAction h t B g p ≥ (sumAction h t B g * sumAction h t B g⁻¹) p at hle
  rw [← map_mul, mul_inv_cancel, map_one] at hle
  exact hle

/-- A high rotation fixes any data restricted to low markers, independently
of the heights of its index labels. -/
theorem high_fixes_data (p : SumData h t B) (i : I) {n : ℕ}
    (hb : ∀ j s, Sum.inr (j,s) ∈ p.dom → t s ≤ n) :
    sumAction h t B (high h t i n) p = p := by
  apply sumAction_fixed
  · simp
  · intro j s he
    refine ⟨rfl, rfl, ?_⟩
    rw [high_rot_apply]
    by_cases hji : j = i
    · subst j; rw [step_self, reduce_step (hb _ _ he)]
    · rw [step_other hji, map_zero]

theorem high_fixes_cut (p : SumData h t B) (i : I) {n : ℕ}
    {X : Set (I ⊕ S)} (hb : ∀ s, Sum.inr s ∈ X → t s ≤ n) :
    sumAction h t B (high h t i n) (cut (endpts I S B) X p) = cut (endpts I S B) X p := by
  apply high_fixes_data
  intro j s he
  rw [cut, PartialAssignment.dom_restrict] at he
  exact hb s (he.2 (show Sum.inr s ∈ endpts I S B (.inr (j,s)) from by simp))

end Motion

/-- Index labels occurring at active table entries. -/
def active (p : SumData h t B) : Set I := Prod.fst '' (Sum.inr ⁻¹' p.dom : Set (I × S))

theorem active_countable (p : SumData h t B) : (active p).Countable :=
  (p.countable_dom.preimage Sum.inr_injective).image Prod.fst

theorem active_cut (p : SumData h t B) (X : Set (I ⊕ S)) :
    active (cut (endpts I S B) X p) ⊆ indices X := by
  rintro _ ⟨⟨i,s⟩, hmem, rfl⟩
  change Sum.inr (i,s) ∈ (cut _ _ _).dom at hmem
  rw [cut, PartialAssignment.dom_restrict] at hmem
  exact hmem.2 (show Sum.inl i ∈ endpts I S B (.inr (i,s)) from by simp)

theorem fixed_cut {X : Set (I ⊕ S)} (p : SumData h t B) {g : Motion h t}
    (hg : g ∈ fixOn h t X (active (cut (endpts I S B) X p))) :
    Motion.sumAction h t B g (cut (endpts I S B) X p) = cut (endpts I S B) X p := by
  apply Motion.sumAction_fixed
  · intro l b hl
    rw [cut, PartialAssignment.dom_restrict] at hl
    exact hg.1 l (hl.2 (by simp))
  · intro i s he
    have hz := (mem_fixOn (active_cut p X)).mp hg |>.2 i ⟨(i,s),he,rfl⟩
    rw [cut, PartialAssignment.dom_restrict] at he
    exact ⟨Sum.inl.inj (hg.1 (.inl i) (he.2 (by simp))),
      Sum.inr.inj (hg.1 (.inr s) (he.2 (by simp))), by rw [hz, map_zero]⟩

theorem fixedR {X : Set (I ⊕ S)} {g : Motion h t} (hg : g ∈ Fix h t X)
    (p : SumData h t B) :
    Motion.sumAction h t B g (cut (endpts I S B) X p) = cut (endpts I S B) X p :=
  fixed_cut p ⟨hg.1, fun x hi => hg.2 x (active_cut p X hi)⟩

variable [PartialOrder D] (d : Motion h t →* (D ≃o D))

theorem openTrigger (p : SumData h t B) (r : D) (X : Set (I ⊕ S))
    (hx : #X ≤ ℵ₁) (hb : ∃ n, ∀ x ∈ X, level h t x ≤ n)
    (hd : ∀ g : Motion h t, (∀ l ∈ X, g.labels l = l) → d g r = r) :
    OpenCondition (system (Motion.sumProductAction B d)) (cut (endpts I S B) X p, r) := by
  let L := active (cut (endpts I S B) X p)
  have a : Admissible h t X L := ⟨hx, hb, active_countable _, active_cut p X⟩
  refine ⟨fixOn h t X L, ⟨X,L,a,le_rfl⟩, ?_⟩
  intro g hg
  rw [system_move, Motion.sumProductAction_apply]
  exact Prod.ext (fixed_cut p hg) (hd g hg.1)

end
end Halving.Support
