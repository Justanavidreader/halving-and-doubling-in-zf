/- Paper reference: Halving-and-doubling.latex, §5.1, (2).
Local quotients and the intersection lemma give the system of injections. -/

import Halving.LocalityIntersection
import Halving.IdealsQuotient

/-!
# Local representations in a cone

For each input name X local at a base diagram, this constructs the
system of injections of Section 5 from the product forcing. Admissibility
consists of locality, a bound on child rank and witnessed membership.
The common representation in the intersection proof remains a member
by decision at the smaller support.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

theorem eqFirst_mono {F : GenericFilter (Data Val)} {s t : D}
    {σ τ : S.Name} (h : s ≤ t) (he : EqFirst S F t σ τ) :
    EqFirst S F s σ τ := by
  obtain ⟨d,hd,he⟩ := he
  exact ⟨d,hd,S.atomic.eq_mono (show (d,s) ≤ (d,t) from ⟨le_rfl,h⟩) he⟩

theorem memFirst_mono {F : GenericFilter (Data Val)} {s t : D}
    {σ τ : S.Name} (h : s ≤ t) (he : MemFirst S F t σ τ) :
    MemFirst S F s σ τ := by
  obtain ⟨d,hd,he⟩ := he
  exact ⟨d,hd,S.atomic.mem_mono (show (d,s) ≤ (d,t) from ⟨le_rfl,h⟩) he⟩

namespace Geometry

variable (G : Geometry S L) (F : GenericFilter (Data Val)) {base : D} {X : S.Name}

/-- The geometric intersection property inside a cone. The base ensures
nonempty intersections on both the index and the marker sides. -/
def InCone (base : D) : Prop :=
  ∀ ⦃v s t : D⦄, v ≤ s → v ≤ t → s ≤ base → t ≤ base →
    ∃ r, r ≤ base ∧ Meets G.labels r s t

def Admissible (X : S.Name) (α : Ordinal.{u}) (s : D) (σ : S.Name) : Prop :=
  G.Local s σ ∧ nameRank σ.raw ≤ α ∧ MemFirst S F s σ X

/-- The quotient interface with forced equality witnessed by F.
No genericity beyond being a filter is needed for this construction. -/
def localNames (α : Ordinal.{u}) (hX : G.Local base X) (hcone : G.InCone base) :
    LocalNames (Set.Iic base) S.Name where
  adm s := G.Admissible F X α s.val
  eq s := EqFirst S F s.val
  equiv _ := eqFirst_equiv S F _
  mono h hx := ⟨G.local_mono h hx.1,hx.2.1,memFirst_mono h hx.2.2⟩
  decide h hx hy := G.first_iff (G.stable_eq hx.1 hy.1) h
  inter := by
    intro v s t σ τ hvs hvt hσ hτ he
    obtain ⟨r,hr,meet⟩ := hcone hvs hvt s.property t.property
    obtain ⟨η,hη,hrank,hes,het⟩ := G.intersection meet hvs hvt hσ.1 hτ.1 he
    have hm := memFirst_of_eq hes hσ.2.2
    have hm' : MemFirst S F r η X :=
      (G.first_iff (G.stable_mem hη (G.local_mono hr hX)) meet.left).mp hm
    exact ⟨⟨r,hr⟩,meet.left,meet.right,η,⟨hη,hrank.trans hσ.2.1,hm'⟩,hes,het⟩

/-- The system of injections for the rank bound of the input. -/
abbrev representation (hX : G.Local base X) (hcone : G.InCone base) :=
  (G.localNames F (nameRank X.raw) hX hcone).system

/-- Every membership test has densely many witnesses equal to an
actual child of X, local on a stronger diagram. -/
theorem local_member (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    {d : Data Val} {r : D} {x : S.Name} (hx : S.atomic.MemF (d,r) x X) :
    ∃ e ≤ d, ∃ s ≤ r, ∃ σ : S.Name, G.Local s σ ∧ nameRank σ.raw < nameRank X.raw ∧
      S.atomic.MemF (e,s) σ X ∧ S.atomic.EqF (e,s) x σ := by
  obtain ⟨⟨e,t⟩,hle,σ,c,hc,hec,he⟩ := S.mem_iff.mp hx (d,r) le_rfl
  obtain ⟨s,hs,hσ⟩ := local_dense σ t
  have h : (e,s) ≤ (e,t) := ⟨le_rfl,hs⟩
  exact ⟨e,hle.1,s,hs.trans hle.2,σ,hσ,nameRank_lt ⟨_,hc⟩,
    S.mem_of_edge hc (h.trans hec),S.atomic.eq_mono h he⟩

end Geometry

end

end Halving.Locality
