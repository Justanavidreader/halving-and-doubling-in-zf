/- Paper reference: Halving-and-doubling.latex, §3.
Rank-bounded names form small representation sets. -/

import Halving.Locality

/-!
# Smallness of the representation sets

A name of rank at most α is coded by a subset of the product of
the condition set with the disjoint union of the earlier name levels.
These levels and therefore the admissible-name quotients can be shrunk
to the same universe as the conditions.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u v w

variable {P : Type w} [Preorder P] {Γ : Type v} [Group Γ]

abbrev Level (S : SymmetricSystem.{u} P Γ) (α : Ordinal.{u}) :=
  {σ : S.Name // nameRank σ.raw ≤ α}

theorem level_small (S : SymmetricSystem.{u} P Γ) (α : Ordinal.{u}) :
    Small.{u} (Level S α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let E := Σ β : Set.Iio α, Level S β.val
    have hpre (β : Set.Iio α) : Small.{u} (Level S β.val) := ih β.val β.property
    have : Small.{u} (Set.Iio α) := by infer_instance
    have : Small.{u} P := S.small_conditions
    have : Small.{u} E := by unfold E; infer_instance
    let code (a : Level S α) : Set (E × P) :=
      {z | ZFSet.pair z.1.2.val.raw (S.code z.2) ∈ a.val.raw}
    have sub {a b : Level S α} (h : code a ⊆ code b) : a.val.raw ⊆ b.val.raw := by
      intro z hz
      obtain ⟨τ,c,rfl,hc,_⟩ := a.val.isName.edges _ hz
      have bound : nameRank τ < α := (nameRank_lt ⟨c,hz⟩).trans_le a.property
      let e : E := ⟨⟨nameRank τ,bound⟩,⟨a.val.child hz,le_rfl⟩⟩
      obtain ⟨p,hp⟩ := S.codeEquiv.surjective ⟨c,hc⟩
      have cp : S.code p = c := congrArg Subtype.val hp
      have mem : (e,p) ∈ code a := by
        change ZFSet.pair τ (S.code p) ∈ a.val.raw
        rwa [cp]
      have hb : ZFSet.pair τ (S.code p) ∈ b.val.raw := h mem
      rwa [cp] at hb
    apply small_of_injective (f := code)
    intro a b hab
    exact Subtype.ext (SymmetricSystem.Name.ext
      (ZFSet.ext fun _ => ⟨fun h => sub hab.le h, fun h => sub hab.ge h⟩))

namespace Geometry

variable {ι L G D : Type u} {Val : ι → Type} [Group G] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) G} (A : Geometry S L)
  (F : GenericFilter (Data Val)) {base : D} {X : S.Name}

theorem admissible_small (α : Ordinal.{u}) (s : D) :
    Small.{u} {σ : S.Name // A.Admissible F X α s σ} := by
  have := level_small S α
  apply small_of_injective (f := fun σ : {σ : S.Name // A.Admissible F X α s σ} =>
    (⟨σ.val,σ.property.2.1⟩ : Level S α))
  exact fun _ _ h => Subtype.ext (congrArg (fun y : Level S α => y.val) h)

theorem rep_small (α : Ordinal.{u}) (hX : A.Local base X) (hcone : A.InCone base)
    (s : Set.Iic base) : Small.{u} ((A.localNames F α hX hcone).Rep s) := by
  let R := A.localNames F α hX hcone
  have : Small.{u} {σ : S.Name // R.adm s σ} := A.admissible_small F α s.val
  exact small_of_surjective (f := fun σ : {σ : S.Name // R.adm s σ} =>
      R.name σ.val σ.property)
    fun x => Quotient.inductionOn x fun σ => ⟨σ,rfl⟩

end Geometry

end

end Halving.Locality
