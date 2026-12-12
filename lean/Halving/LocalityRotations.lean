/- Paper reference: Halving-and-doubling.latex, §6.
Rotations divisible by 2^m fix data at markers of level at most m. -/

import Halving.LocalityTransport
import Halving.SupportTrigger
import Halving.OrbitsRotations
import Halving.CodesAction
import Halving.CodesMotion

/-!
# Rotations invisible on a local diagram

A rotation divisible by 2^m fixes the data restricted to markers of
level at most m. The trace argument then transports admissibility and
equality without changing the first-coordinate filter. This supplies
the local rotation action on the canonical fibres.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Cycles Halving.Codes

namespace Halving.Locality

noncomputable section
universe u v

variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ} {L : Set I}

/-- All rotations in the subgroup, including simultaneous rotations
at finitely many sites, act trivially on these entries. -/
theorem spin_fixes_cut {m : ℕ} {J : Set (I ⊕ S)} {g : Rotation h}
    (hg : g ∈ rotationGroup h Lᶜ m) (low : ∀ s, Sum.inr s ∈ J → t s ≤ m)
    (p : SumData h t B) :
    Motion.sumAction h t B (Motion.spin t g) (cut (endpts I S B) J p) =
      cut (endpts I S B) J p := by
  apply Motion.sumAction_fixed
  · simp
  · intro i s he
    rw [cut,PartialAssignment.dom_restrict] at he
    have hs := low s (he.2 (show Sum.inr s ∈ endpts I S B (.inr (i,s)) from by simp))
    refine ⟨rfl,rfl,?_⟩
    change reduce (h i) (t s) (g i) = 0
    obtain ⟨y,_,rfl⟩ := hg
    rw [DFinsupp.nsmul_apply,nsmul_eq_mul,map_mul,reduce_step hs,zero_mul]

namespace Geometry

variable [PartialOrder D] {P : Type v} [Group P]
  {d : Motion h t →* (D ≃o D)}
  (G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S))
  {F : GenericFilter (SumData h t B)} {α : Ordinal.{u}}
  {base : D} {X : (system (Motion.sumProductAction B d)).Name}
  (hX : G.Local base X) (hc : G.InCone base)
  (R : Layout h t L P (Set.Iic base))

theorem sum_action (g : Motion h t) (p : SumData h t B) (s : D) :
    G.onR g p = Motion.sumAction h t B g p ∧ G.onD g s = d g s := by
  have hm := G.move g p s
  rw [system_move, Motion.sumProductAction_apply] at hm
  exact Prod.mk.inj hm.symm

theorem fixed_at (hf : ∀ s : Set.Iic base, G.root s.val = Fix h t (R.labels s)) :
    ∀ s a, (G.localNames F α hX hc).adm s a → ∀ g ∈ Fix h t (R.labels s), g • a = a := by
  intro s a ha g hg
  exact ha.1 g ((hf s).symm ▸ hg)

/-- No rotation from the permitted subgroup changes the underlying
diagram. Only the restriction of the data on this diagram needs to be
fixed. -/
theorem invisible (hG : G.Equivariant) (he : G.endpts = Support.endpts I S B)
    (hs : ∀ (a : Rotation h) (s : D), d (Motion.spin t a) s = s)
    (hm : ∀ (s : Set.Iic base) j, Sum.inr j ∈ G.labels s.val → t j ≤ t (R.root s).2)
    (hfix : ∀ a : Rotation h, On Lᶜ a → Motion.spin t a • X = X) (m : ℕ) :
    (G.localNames F α hX hc).Invisible (rotationGroup h Lᶜ m)
      (fun s => t (R.root s).2 ≤ m) := by
  have fixed (a : Rotation h) (s : Set.Iic base) : G.onD (Motion.spin t a) s.val = s.val :=
    (G.sum_action _ ⊤ s.val).2.trans (hs a s.val)
  have trace (s : Set.Iic base) (low : t (R.root s).2 ≤ m)
      (a : Rotation h) (ha : a ∈ rotationGroup h Lᶜ m) :
      G.PreservesTrace F F s.val (Motion.spin t a) := by
    intro p
    rw [(G.sum_action _ _ s.val).1]
    unfold Geometry.restrict
    rw [he,spin_fixes_cut ha (fun j hj => (hm s j hj).trans low)]
  refine ⟨fun hde hd => (R.marker_anti hde).trans hd,?_,?_⟩
  · intro s low a ha σ hσ
    have e := (G.adm_iff_of_trace (α := α) hG (trace s low a ha)
      (G.local_mono s.property hX) σ).mp hσ
    rw [fixed a s,hfix a (on_of_mem_rotationGroup ha)] at e
    exact e
  · intro s low a ha σ τ hσ hτ heq
    have e := (G.eq_iff_of_trace hG (trace s low a ha) hσ.1 hτ.1).mp heq
    rw [fixed a s] at e
    exact e

end Geometry

end

end Halving.Locality
