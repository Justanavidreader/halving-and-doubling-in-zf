/- Paper reference: Halving-and-doubling.latex, §§3.2 and 6.1, Lemma 5.
A restriction of one data condition transfers admissibility, descent and equality. -/

import Halving.ConditionAssemblyRepresentatives
import Halving.LocalityPaste

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Locality

namespace Halving.Locality.Geometry

noncomputable section

universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {E : GenericFilter (Data Val)} {X x y : S.Name} {α : Ordinal.{u}}
  {p q : Data Val} {base r s t v : D}

/-- Pasting outside the support gives a principal filter through the
original witness with the same local trace as the placed one. -/
theorem transfer_principal (g : Γ) (r : D) (p q : Data Val)
    (h : q ≤ G.onR g (G.restrict p r)) :
    ∃ e ≤ p, G.PreservesTrace (principal e) (principal q) r g := by
  let J := {i | G.endpts i ⊆ G.labels r}
  let a := (G.onR g).symm q
  have ha : G.onR g a = q := (G.onR g).apply_symm_apply _
  have h' : a ≤ p.restrict J := (G.onR g).le_iff_le.mp (ha.symm ▸ h)
  refine ⟨paste J p a, paste_le J p h', fun b => ?_⟩
  change paste J p a ≤ b.restrict J ↔ q ≤ G.onR g (b.restrict J)
  rw [paste_restrict, ← ha, OrderIso.le_iff_le]

/-- A representative remains a representative when its diagram is strengthened. -/
theorem representsAt_target_mono (h : s ≤ t) :
    G.RepresentsAt E X α r t x → G.RepresentsAt E X α r s x := by
  rintro ⟨y, hy, he⟩
  exact ⟨y, ⟨G.local_mono h hy.1, hy.2.1, memFirst_mono h hy.2.2⟩, he⟩

/-- When both names are local on a copy, the equality test may use
the copy instead of the stronger common source. -/
theorem representsAt_incl_iff (h : r ≤ s) (hst : s ≤ t) (hx : G.Local s x) :
    G.RepresentsAt E X α r t x ↔ G.RepresentsAt E X α s t x := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, (G.first_iff (G.stable_eq (G.local_mono hst hy.1) hx) h).mp he⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, eqFirst_mono h he⟩

/-- Strengthening the data preserves the witness for a replacement test. -/
theorem representsAt_mono_data (h : q ≤ p) :
    G.RepresentsAt (principal p) X α r s x → G.RepresentsAt (principal q) X α r s x := by
  rintro ⟨y, ⟨hl, hr, d, hd, hm⟩, e, he, eq⟩
  exact ⟨y, ⟨hl, hr, d, h.trans hd, hm⟩, e, h.trans he, eq⟩

/-- Lemma 4 applied to two local names, one known to represent a member
of the input. Its rank bound suffices for the common representative. -/
theorem representsAt_of_local_eq (meet : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hX : G.Local r X) (hx : G.Admissible E X α s x) (hy : G.Local t y)
    (eq : EqFirst S E v x y) : G.RepresentsAt E X α v r x := by
  obtain ⟨z, hz, hRank, he, _⟩ := G.intersection meet hvs hvt hx.1 hy eq
  have hm := (G.first_iff (G.stable_mem hz hX) meet.left).mp (memFirst_of_eq he hx.2.2)
  exact ⟨z, ⟨hz, hRank.trans hx.2.1, hm⟩, eqFirst_mono hvs he⟩

/-- The intersection of the two coordinate representatives supplies
the representative on the combined diagram. -/
theorem representsAt_meet (meet : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hX : G.Local r X) (ha : G.RepresentsAt E X α v s x) (hb : G.RepresentsAt E X α v t x) :
    G.RepresentsAt E X α v r x := by
  obtain ⟨a, ha, ea⟩ := ha
  obtain ⟨b, hb, eb⟩ := hb
  have eq := (eqFirst_equiv S E v).trans ea ((eqFirst_equiv S E v).symm eb)
  obtain ⟨z, hz, ez⟩ := G.representsAt_of_local_eq meet hvs hvt hX ha hb.1 eq
  exact ⟨z, hz, (eqFirst_equiv S E v).trans ez ea⟩

/-- Above the source, availability at one condition is exactly descent
in the principal presentation. -/
theorem representsAt_iff_idealAt {r s : Set.Iic base} (h : r ≤ s) :
    G.RepresentsAt (principal p) X α r.val s.val x ↔ s ∈ G.idealAt X α (base := base) r x p := by
  constructor
  · rintro ⟨y, hy, eq⟩
    exact ⟨s, h, le_rfl, y, atData_of_principal hy, eqF_of_principal eq⟩
  · rintro ⟨t, _, hst, y, hy, eq⟩
    exact ⟨y, (G.atData_incl hst hy).adm (principal_self p), p, principal_self p, eq⟩

/-- The tests at positions above the source determine the entire ideal,
including its downward closure. -/
theorem idealAt_eq_of_tests {r : Set.Iic base}
    (test : ∀ s : Set.Iic base, r ≤ s →
      (G.RepresentsAt (principal p) X α r.val s.val x ↔
        G.RepresentsAt (principal q) X α r.val s.val y)) :
    G.idealAt X α (base := base) r x p = G.idealAt X α (base := base) r y q := by
  ext s
  constructor
  · rintro ⟨t, hrt, hst, z, hz, eq⟩
    have h : G.RepresentsAt (principal q) X α r.val t.val y :=
      (test t hrt).mp ⟨z, hz.adm (principal_self p), p, principal_self p, eq⟩
    obtain ⟨z, hz, eq⟩ := h
    exact ⟨t, hrt, hst, z, atData_of_principal hz, eqF_of_principal eq⟩
  · rintro ⟨t, hrt, hst, z, hz, eq⟩
    have h : G.RepresentsAt (principal p) X α r.val t.val x :=
      (test t hrt).mpr ⟨z, hz.adm (principal_self q), q, principal_self q, eq⟩
    obtain ⟨z, hz, eq⟩ := h
    exact ⟨t, hrt, hst, z, atData_of_principal hz, eqF_of_principal eq⟩

end

end Halving.Locality.Geometry
