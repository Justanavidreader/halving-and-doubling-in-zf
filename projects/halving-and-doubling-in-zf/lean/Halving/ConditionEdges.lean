/- Paper reference: Halving-and-doubling.latex, §7.1.
The least possible joint code identifies paired orbits by a diagonal equivariant bijection. -/

import Halving.ConditionCodes
import Halving.BooleanPairing

/-!
# Lifting the pairing from codes to names at individual conditions

This is the condition version of §7.1 of Halving-and-doubling.latex. If
two point orbits are paired, the least **joint** record that can still
occur decides the bijection between them. Equal point stabilizers turn
uniqueness up to diagonal rotation into uniqueness at a given point.
-/

namespace Halving.ConditionCodes

open BooleanPairing
universe u v w a
variable {P : Type u} {K : Type v} {X : Type w} {C : Type a}
  [PartialOrder P] [AddCommGroup K] [AddAction K X]
variable (A : ConditionCodes P K X C) (r : C → C → Prop)
  (s : C × C → C × C → Prop) [IsWellOrder (C × C) s]
  {p q : P} {x y z x' y' : X} {c d b : C}

/-- Check finite parity only below the working condition. In particular,
the root need be infinite only on the cone where the graph will be used. -/
def Good (p : P) : Prop :=
  ∀ q ≤ p, ∀ F : Finset C, (∀ c ∈ F, A.occ r q c) →
    (∀ t ≤ q, ∀ c, A.occ r t c → c ∈ F) → Even F.card

theorem good_of_even (he : FiniteEven (A.occ r)) (p : P) : A.Good r p :=
  fun q _ => he q

theorem good_mono (h : q ≤ p) (a : A.Good r p) : A.Good r q :=
  fun t ht => a t (ht.trans h)

/-- This restriction is intrinsic, so it commutes with changes of support. -/
def eligible (p : P) (c : C) := A.Good r p ∧ A.occ r p c

theorem eligible_mono : OccupancyMonotone (A.eligible r) :=
  fun _ _ _ le e => ⟨A.good_mono r le e.1,A.occ_mono r le e.2⟩

theorem eligible_even : FiniteEven (A.eligible r) := by
  intro p F h k
  rcases F.eq_empty_or_nonempty with hF|⟨c,hc⟩
  · simp [hF]
  · have g := (h c hc).1
    exact g p le_rfl F (fun x hx => (h x hx).2)
      (fun t ht x htx => k t ht x ⟨A.good_mono r ht g,htx⟩)

/-- A representative pair, labelled by the two point codes and the joint code. -/
def pairAt (p : P) (x y : X) (c d b : C) : Prop :=
  A.live p x ∧ A.live p y ∧ A.code r p x c ∧ A.code r p y d ∧ A.first r p x y b

def minimal (p : P) (c d b : C) : Prop :=
  ∀ q ≤ p, ∀ x y e, A.pairAt r q x y c d e → ¬ r e b

def edge (p : P) (x y : X) : Prop :=
  ∃ c d b, A.pairAt r p x y c d b ∧ rel s (A.eligible r) p c d ∧ A.minimal r p c d b

theorem pair_mono (h : q ≤ p) (a : A.pairAt r p x y c d b) : A.pairAt r q x y c d b :=
  ⟨A.live_mono h a.1,A.live_mono h a.2.1,A.code_mono r h a.2.2.1,
   A.code_mono r h a.2.2.2.1,A.first_mono r h a.2.2.2.2⟩

theorem edge_mono (le : q ≤ p) (a : A.edge r s p x y) : A.edge r s q x y := by
  obtain ⟨c,d,b,ha,hb,hc⟩ := a
  exact ⟨c,d,b,A.pair_mono r le ha,rel_mono s _ (A.eligible_mono r) le hb,
    fun t ht => hc t (ht.trans le)⟩

theorem edge_live (a : A.edge r s p x y) : A.live p x ∧ A.live p y := by
  obtain ⟨_,_,_,ha,_⟩ := a
  exact ⟨ha.1,ha.2.1⟩

variable [IsWellOrder C r]

theorem code_congr (h : A.eq p x y) (a : A.code r p x c) (b : A.code r p y d) : c = d :=
  (A.code_iff r a b).mpr ⟨0,by rwa [zero_vadd]⟩

theorem edge_asymm (a : A.edge r s p x y) (a' : A.edge r s p y' x')
    (ex : A.eq p x x') (ey : A.eq p y y') : False := by
  obtain ⟨c,d,_,⟨_,_,hc,hd,_⟩,ha,_⟩ := a
  obtain ⟨d',c',_,⟨_,_,hd',hc',_⟩,ha',_⟩ := a'
  obtain rfl := A.code_congr r ex hc hc'
  obtain rfl := A.code_congr r ey hd hd'
  exact rel_asymm s _ ha ha'

theorem edge_parallel (a : A.edge r s p x y) (a' : A.edge r s p x' y') :
    ∀ {k : K}, A.eq p (k +ᵥ x) x' → A.eq p (k +ᵥ y) y' := by
  obtain ⟨c,d,b,h,he,hb⟩ := a
  obtain ⟨c',d',b',h',he',hb'⟩ := a'
  intro k hk
  obtain rfl := (A.code_iff r h.2.2.1 h'.2.2.1).mpr ⟨k,hk⟩
  obtain rfl := rel_mate_unique s _ (.inl he) (.inl he')
  have same : b = b' := by
    rcases trichotomous_of r b b' with l|l|l
    · exact (hb' p le_rfl x y b h l).elim
    · exact l
    · exact (hb p le_rfl x' y' b' h' l).elim
  obtain ⟨l,hl,hy⟩ := (A.first_iff r h.2.2.2.2 h'.2.2.2.2).mp same
  have hkl := A.eq_vadd ((A.equiv p).trans hk ((A.equiv p).symm hl)) (-l)
  rw [neg_vadd_vadd, vadd_vadd] at hkl
  have hky := A.eq_vadd (A.same_stabilizer h.1 h.2.1 (-l+k) hkl) l
  rw [vadd_vadd,add_neg_cancel_left] at hky
  exact (A.equiv p).trans hky hy

/-- Equality of either endpoint forces equality of the other. -/
theorem edge_inj (a : A.edge r s p x y) (a' : A.edge r s p x' y')
    (ey : A.eq p y y') : A.eq p x x' := by
  have anc := a
  have anc' := a'
  obtain ⟨c,d,b,h,he,hb⟩ := a
  obtain ⟨c',d',b',h',he',hb'⟩ := a'
  obtain rfl := A.code_congr r ey h.2.2.2.1 h'.2.2.2.1
  have same := rel_mate_unique s _ (.inr he) (.inr he')
  obtain ⟨k,hk⟩ := (A.code_iff r h.2.2.1 h'.2.2.1).mp same
  have ky := A.edge_parallel r s anc anc' hk
  have fix := A.same_stabilizer h.2.1 h.1 k ((A.equiv p).trans ky ((A.equiv p).symm ey))
  exact (A.equiv p).trans ((A.equiv p).symm fix) hk

theorem edge_unique (hy : A.edge r s p x y ∨ A.edge r s p y x)
    (hz : A.edge r s p x' z ∨ A.edge r s p z x') (ex : A.eq p x x') : A.eq p y z := by
  rcases hy with a|a <;> rcases hz with b|b
  · have he := A.edge_parallel r s a b (k := 0) (by rwa [zero_vadd])
    simpa only [zero_vadd] using he
  · obtain ⟨c,d,_,h,he,_⟩ := a
    obtain ⟨c',d',_,h',he',_⟩ := b
    obtain rfl := A.code_congr r ex h.2.2.1 h'.2.2.2.1
    obtain rfl := rel_mate_unique s _ (.inl he) (.inr he')
    exact (rel_asymm s _ he he').elim
  · obtain ⟨c,d,_,h,he,_⟩ := a
    obtain ⟨c',d',_,h',he',_⟩ := b
    obtain rfl := A.code_congr r ex h.2.2.2.1 h'.2.2.1
    obtain rfl := rel_mate_unique s _ (.inr he) (.inl he')
    exact (rel_asymm s _ he' he).elim
  · exact A.edge_inj r s a b ex

omit [IsWellOrder C r] in
theorem edge_translate (h : A.edge r s p x y) (k : K)
    (ex : A.eq p (k +ᵥ x) x') (ey : A.eq p (k +ᵥ y) y')
    (hx : A.live p x') (hy : A.live p y') : A.edge r s p x' y' := by
  obtain ⟨c,d,b,⟨_,_,u,v,w⟩,t,m⟩ := h
  have h₁ := A.undo ex
  have h₂ := A.undo ey
  exact ⟨c,d,b,⟨hx,hy,A.first_shift r h₁ h₁ u,A.first_shift r h₂ h₂ v,
    A.first_shift r h₁ h₂ w⟩,t,m⟩

theorem edge_realize (hx : A.live p x) (hy : A.live p y)
    (xc : A.code r p x c) (yd : A.code r p y d) (pair : rel s (A.eligible r) p c d) :
    ∃ q ≤ p, (∃ z, A.edge r s q x z) ∧ (∃ z, A.edge r s q z y) := by
  let T := {b | ∃ q ≤ p, ∃ x y, A.pairAt r q x y c d b}
  have ne : T.Nonempty := by
    obtain ⟨q,hq,b,hb⟩ := A.first_dense r hx hy
    exact ⟨b,q,hq,x,y,A.live_mono hq hx,A.live_mono hq hy,
      A.code_mono r hq xc,A.code_mono r hq yd,hb⟩
  have wf : WellFounded r := IsWellOrder.wf
  obtain ⟨q,hq,x',y',a⟩ := wf.min_mem T ne
  have chosen : A.edge r s q x' y' :=
    ⟨c,d,_,a,rel_mono s _ (A.eligible_mono r) hq pair,
      fun t ht u v e ha => wf.not_lt_min T ⟨t,ht.trans hq,u,v,ha⟩⟩
  obtain ⟨k,hk⟩ := (A.code_iff r a.2.2.1 (A.code_mono r hq xc)).mp rfl
  obtain ⟨l,hl⟩ := (A.code_iff r a.2.2.2.1 (A.code_mono r hq yd)).mp rfl
  exact ⟨q,hq,
    ⟨_,A.edge_translate r s chosen k hk ((A.equiv q).refl _) (A.live_mono hq hx)
      (A.live_vadd a.2.1 k)⟩,
    ⟨_,A.edge_translate r s chosen l ((A.equiv q).refl _) hl (A.live_vadd a.1 l)
      (A.live_mono hq hy)⟩⟩

theorem edge_dense (he : A.Good r p) (hcl : CountablyClosed P) (hx : A.live p x) :
    ∃ q ≤ p, ∃ y, A.edge r s q x y ∨ A.edge r s q y x := by
  obtain ⟨a,ha,c,hc⟩ := A.code_dense r hx
  have hxc := A.live_mono ha hx
  have good : A.eligible r a c := ⟨A.good_mono r ha he,x,hxc,hc⟩
  obtain ⟨b,hb,d,h⟩ := rel_dense s _ (A.eligible_mono r) (A.eligible_even r) hcl good
  have hxb := A.live_mono hb hxc
  have cb := A.code_mono r hb hc
  rcases h with h|h
  · obtain ⟨y,hy,hd⟩ := (rel_occupied s _ h).2.2
    obtain ⟨q,hq,⟨z,hz⟩,_⟩ := A.edge_realize r s hxb hy cb hd h
    exact ⟨q,hq.trans (hb.trans ha),z,.inl hz⟩
  · obtain ⟨y,hy,hd⟩ := (rel_occupied s _ h).1.2
    obtain ⟨q,hq,_,z,hz⟩ := A.edge_realize r s hy hxb hd cb h
    exact ⟨q,hq.trans (hb.trans ha),z,.inr hz⟩

end Halving.ConditionCodes
