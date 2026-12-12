/- Paper reference: Halving-and-doubling.latex, §3.
This auxiliary mixed-name construction exhibits two possible values below every member of a
chosen filter. -/

import Halving.SupportSplit
import Halving.Assembly

/-!
# A mixed name defeating continuity at a filter

An activation deciding a single bit suffices to switch between two
local representatives, without increasing the rank or enlarging their
common diagram. The mixed name is a member since the activations are
predense. It can equal either endpoint below every member of the given
first-coordinate filter.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Support.Split

open Halving.Locality
open scoped Cardinal
noncomputable section
universe u
variable {I J B D : Type u} {h : I → ℕ} {t : J → ℕ}
  [PartialOrder D] [OrderTop D]
  {d : Motion h t →* (D ≃o D)}

local notation "M" => system (Motion.sumProductAction B d)

omit [OrderTop D] in
private theorem name_stab (σ : (M).Name) :
    MulAction.stabilizer (Motion h t) σ ∈ (M).filter := by
  obtain ⟨X,L,ha,hs⟩ := name_support _ σ
  exact ⟨X,L,ha,fun g hg => MulAction.mem_stabilizer_iff.mpr (hs g hg)⟩

variable {G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ J)}
    {F : GenericFilter (SumData h t B)} {X : (system (Motion.sumProductAction B d)).Name} {r : D} {l : I ⊕ J}

/-- Mix the two names along the two branches of a test from one label. -/
theorem mix_members (a : Test F l) (hr : ∀ g ∈ G.root r, g.labels l = l)
    (f : Bool → (M).Name)
    (hf : ∀ s, G.Admissible F X (nameRank X.raw) r (f s)) :
    ∃ z : (M).Name, G.Admissible F X (nameRank X.raw) r z ∧
      ∀ e : SumData h t B, e ∈ F → ∀ s : Bool, ∃ b ≤ e, (M).atomic.EqF (b,r) z (f s) := by
  let H := fixOn h t {l} ∅ ⊓
    (MulAction.stabilizer (Motion h t) (f true) ⊓ MulAction.stabilizer (Motion h t) (f false))
  have Hmem : H ∈ (M).filter := by
    have h1 : fixOn h t {l} ∅ ∈ (M).filter := by
      refine ⟨{l}, ∅, ⟨?_,⟨level h t l, ?_⟩, Set.countable_empty, Set.empty_subset _⟩, le_rfl⟩
      · rw [Cardinal.mk_singleton]
        exact Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum
      · rintro _ rfl; exact le_rfl
    exact (M).normal.2.2.1 _ _ h1
      ((M).normal.2.2.1 _ _ (name_stab _) (name_stab _))
  have root : G.root r ≤ H := by
    intro g hg
    refine ⟨⟨?_, fun _ h => h.elim⟩,
      MulAction.mem_stabilizer_iff.mpr ((hf true).1 g hg),
      MulAction.mem_stabilizer_iff.mpr ((hf false).1 g hg)⟩
    rintro _ rfl
    exact hr g hg
  let R (i : Stage.{u} × Bool) := f i.2
  let c (i : Stage.{u} × Bool) : SumData h t B × D := (a.cond i,⊤)
  have pointwise (g : Motion h t) (hg : g ∈ H) (i : Stage.{u} × Bool) :
      ∃ j, R j = g • R i ∧ c j = (M).move g (c i) := by
    refine ⟨i, ?_, ?_⟩
    · unfold R
      cases i.2 with
      | true => exact (MulAction.mem_stabilizer_iff.mp hg.2.1).symm
      | false => exact (MulAction.mem_stabilizer_iff.mp hg.2.2).symm
    · simp only [c, system_move, Motion.sumProductAction_apply, a.fixed g (hg.1.1 l rfl),
        OrderIso.map_top]
  let z := (M).equivariantMix R c H Hmem pointwise
  have eq (i) : (M).atomic.EqF (c i) z (R i) := by
    apply (M).eq_equivariantMix_at
    intro j k p hp hq
    unfold R
    rw [a.unique j k p.1 hp.1 hq.1]
    exact (M).atomic.eq_refl p _
  obtain ⟨b0,hb0,h0⟩ := (hf false).2.2
  obtain ⟨b1,hb1,h1⟩ := (hf true).2.2
  obtain ⟨b,hb,hb₀,hb₁⟩ := F.directed b0 hb0 b1 hb1
  have hm (s : Bool) : (M).atomic.MemF (OrderDual.ofDual b,r) (f s) X := by
    cases s with
    | false => exact (M).atomic.mem_mono (show (OrderDual.ofDual b,r) ≤ (b0,r) from
        ⟨hb₀,le_rfl⟩) h0
    | true => exact (M).atomic.mem_mono (show (OrderDual.ofDual b,r) ≤ (b1,r) from
        ⟨hb₁,le_rfl⟩) h1
  refine ⟨z, ⟨fun g hg => (M).equivariantMix_fixed R c H Hmem pointwise g (root hg),
    nameRank_mix R c H Hmem pointwise (fun i => (hf i.2).2.1), _, hb, ?_⟩, ?_⟩
  · apply (M).atomic_regular.2
    rintro ⟨p,s⟩ hps
    obtain ⟨i,q,hq,hc⟩ := a.dense p
    have he := (M).atomic.eq_mono (show (q,s) ≤ c i from ⟨hc,le_top⟩) (eq i)
    refine ⟨(q,s),⟨hq,le_rfl⟩, ((M).atomic.mem_congr he ((M).atomic.eq_refl _ X)).mpr ?_⟩
    exact (M).atomic.mem_mono (show (q,s) ≤ (OrderDual.ofDual b,r) from
      ⟨hq.trans hps.1,hps.2⟩) (hm i.2)
  · intro p hp s
    obtain ⟨i,q,hq,hc⟩ := a.both p hp s
    exact ⟨q,hq,(M).atomic.eq_mono (show (q,r) ≤ c (i,s) from ⟨hc,le_top⟩) (eq (i,s))⟩

end
end Halving.Support.Split
