/- Paper reference: Halving-and-doubling.latex, §5.
Restricted first-filter data determine the availability ideal. -/

import Halving.LocalityTransport

/-!
# Recovering the availability ideal from one restricted filter

For every weaker representation one only needs the restriction to
the starting diagram. The same calculation works after a motion to a
different placement, whether or not the first filters agree elsewhere.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

namespace Geometry

variable (G : Geometry S L) {F F' : GenericFilter (Data Val)}
  {α : Ordinal.{u}} {g : Γ} {base base' : D} {σ X X' : S.Name}

/-- Direct test that σ can be represented at u. -/
def RepresentsAt (F : GenericFilter (Data Val)) (X : S.Name) (α : Ordinal.{u})
    (s u : D) (σ : S.Name) : Prop :=
  ∃ τ, G.Admissible F X α u τ ∧ EqFirst S F s τ σ

theorem representsAt_iff {s u : D}
    (hG : G.Equivariant) (h : G.PreservesTrace F F' s g) (hx : g • X = X')
    (hX : G.Local u X) (hs : s ≤ u) (hσ : G.Local s σ) :
    G.RepresentsAt F X α s u σ ↔
      G.RepresentsAt F' X' α (G.onD g s) (G.onD g u) (g • σ) := by
  subst X'
  constructor
  · rintro ⟨τ,hτ,he⟩
    exact ⟨g • τ,(G.adm_iff_of_trace hG (G.trace_weaken h hs) hX τ).mp hτ,
      (G.eq_iff_of_trace hG h (G.local_mono hs hτ.1) hσ).mp he⟩
  · rintro ⟨τ,hτ,he⟩
    obtain ⟨τ,ht⟩ := (MulAction.toPerm g : Equiv.Perm S.Name).surjective τ
    change g • τ = _ at ht
    subst_vars
    have ha := (G.adm_iff_of_trace hG (G.trace_weaken h hs) hX τ).mpr hτ
    exact ⟨τ,ha,(G.eq_iff_of_trace hG h (G.local_mono hs ha.1) hσ).mpr he⟩

theorem mem_ideal_iff {s t : Set.Iic base} (hX : G.Local base X) (hc : G.InCone base)
    (ha : G.Admissible F X α s.val σ) :
    t ∈ (G.localNames F α hX hc).system.ideal s
      ((G.localNames F α hX hc).name σ ha) ↔
      ∃ u : Set.Iic base, s ≤ u ∧ t ≤ u ∧ G.RepresentsAt F X α s.val u.val σ := by
  let A := G.localNames F α hX hc
  constructor
  · rintro ⟨u,hs,ht,hu⟩
    exact ⟨u,hs,ht,(A.descends_name_iff σ ha hs).mp hu⟩
  · rintro ⟨u,hs,ht,hu⟩
    exact ⟨u,hs,ht,(A.descends_name_iff σ ha hs).mpr hu⟩

/-- The *whole* availability ideal is transported, including diagrams
incomparable with the original position. -/
theorem ideal_of_trace {s : Set.Iic base}
    (hG : G.Equivariant) (h : G.PreservesTrace F F' s.val g)
    (hb : G.onD g base = base') (hx : g • X = X')
    (hX : G.Local base X) (hY : G.Local base' X')
    (hc : G.InCone base) (hc' : G.InCone base')
    (ha : G.Admissible F X α s.val σ)
    (ha' : G.Admissible F' X' α (G.onD g s.val) (g • σ)) :
    (G.localNames F' α hY hc').system.ideal (G.coneIso hb s)
      ((G.localNames F' α hY hc').name (g • σ) ha') =
      G.coneIso hb '' (G.localNames F α hX hc).system.ideal s
        ((G.localNames F α hX hc).name σ ha) := by
  ext t
  rw [G.mem_ideal_iff hY hc' ha']
  constructor
  · rintro ⟨u,hs,ht,hu⟩
    obtain ⟨u,rfl⟩ := (G.coneIso hb).surjective u
    obtain ⟨t,rfl⟩ := (G.coneIso hb).surjective t
    have le := (G.coneIso hb).le_iff_le.mp hs
    refine ⟨t,(G.mem_ideal_iff hX hc ha).mpr
      ⟨u,le,(G.coneIso hb).le_iff_le.mp ht,?_⟩,rfl⟩
    exact (G.representsAt_iff hG h hx (G.local_mono u.property hX) le ha.1).mpr hu
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨u,hs,htu,hu⟩ := (G.mem_ideal_iff hX hc ha).mp ht
    exact ⟨G.coneIso hb u,(G.coneIso hb).monotone hs,(G.coneIso hb).monotone htu,
      (G.representsAt_iff hG h hx (G.local_mono u.property hX) hs ha.1).mp hu⟩

end Geometry

end

end Halving.Locality
