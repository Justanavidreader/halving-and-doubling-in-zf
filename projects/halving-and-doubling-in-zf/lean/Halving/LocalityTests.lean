/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Countably many successful positions suffice for a witness covering all placements. -/

import Halving.LocalityPaste
import Halving.CopyingTests

/-!
# One restricted witness for local copying

Tests may run over an uncountable list of candidate subdiagrams. Only
the successful subdiagrams and the additional list of equality partners
need be countable. The same witness handles all placements, including
ones at a different first filter.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient
open Halving.Copying

namespace Halving.Locality

noncomputable section
universe u v w

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} {Z : Type v} {W : Type w}

namespace Geometry

variable (G : Geometry S L) {F : GenericFilter (Data Val)}
  {α : Ordinal.{u}} {s : D} {X σ : S.Name}
  {u : Z → D} {ρ : W → S.Name}

/-- One ground list of tests. The first test is admissibility.
Each remaining test asks for descent or for a local equality. -/
def copyTests (X : S.Name) (α : Ordinal.{u}) (s : D) (σ : S.Name)
    (u : Z → D) (ρ : W → S.Name) : Unit ⊕ Z ⊕ W → Data Val → Prop
  | .inl _, d => G.Local s σ ∧ nameRank σ.raw ≤ α ∧ S.atomic.MemF (d,s) σ X
  | .inr (.inl z), d => ∃ τ : S.Name, G.Local (u z) τ ∧ nameRank τ.raw ≤ α ∧
      S.atomic.MemF (d,u z) τ X ∧ S.atomic.EqF (d,s) τ σ
  | .inr (.inr i), d => S.atomic.EqF (d,s) (ρ i) σ

theorem copyTests_mono (z : Unit ⊕ Z ⊕ W) {a b : Data Val} (h : b ≤ a) :
    G.copyTests X α s σ u ρ z a → G.copyTests X α s σ u ρ z b := by
  have le (t : D) : (b,t) ≤ (a,t) := ⟨h,le_rfl⟩
  rcases z with _ | z | i
  · rintro ⟨hl,hr,hm⟩
    exact ⟨hl,hr,S.atomic.mem_mono (le s) hm⟩
  · rintro ⟨τ,hl,hr,hm,he⟩
    exact ⟨τ,hl,hr,S.atomic.mem_mono (le (u z)) hm,S.atomic.eq_mono (le s) he⟩
  · exact S.atomic.eq_mono (le s)

theorem observed_adm :
    Sum.inl () ∈ observed (G.copyTests X α s σ u ρ) F ↔ G.Admissible F X α s σ := by
  constructor
  · rintro ⟨d,hd,hl,hr,hm⟩
    exact ⟨hl,hr,⟨d,hd,hm⟩⟩
  · rintro ⟨hl,hr,d,hd,hm⟩
    exact ⟨d,hd,hl,hr,hm⟩

theorem observed_rep (z : Z) :
    Sum.inr (Sum.inl z) ∈ observed (G.copyTests X α s σ u ρ) F ↔
      G.RepresentsAt F X α s (u z) σ := by
  constructor
  · rintro ⟨d,hd,τ,hl,hr,hm,he⟩
    exact ⟨τ,⟨hl,hr,d,hd,hm⟩,d,hd,he⟩
  · rintro ⟨τ,⟨hl,hr,d,hd,hm⟩,e,he,heq⟩
    obtain ⟨a,ha,had,hae⟩ := F.directed d hd e he
    exact ⟨a,ha,τ,hl,hr,S.atomic.mem_mono
      (show (OrderDual.ofDual a,u z) ≤ (d,u z) from ⟨had,le_rfl⟩) hm,
      S.atomic.eq_mono (show (OrderDual.ofDual a,s) ≤ (e,s) from ⟨hae,le_rfl⟩) heq⟩

theorem observed_eq (i : W) :
    Sum.inr (Sum.inr i) ∈ observed (G.copyTests X α s σ u ρ) F ↔
      EqFirst S F s (ρ i) σ := Iff.rfl

theorem observed_countable [Countable W]
    (hc : {z | G.RepresentsAt F X α s (u z) σ}.Countable) :
    (observed (G.copyTests X α s σ u ρ) F).Countable := by
  let A : Set (Unit ⊕ Z ⊕ W) := {Sum.inl ()}
  let left : Z → Unit ⊕ Z ⊕ W := fun z => Sum.inr (Sum.inl z)
  let right : W → Unit ⊕ Z ⊕ W := fun i => Sum.inr (Sum.inr i)
  have h : A.Countable := Set.countable_singleton _
  apply (h.union ((hc.image left).union (Set.countable_range right))).mono
  rintro (_ | z | i) hz
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨z,(G.observed_rep z).mp hz,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,rfl⟩)

/-- The density claim for the prescribed answers. -/
theorem copyTests_dense [Countable W]
    (hc : {z | G.RepresentsAt F X α s (u z) σ}.Countable) :
    Dense (testSet (G.copyTests X α s σ u ρ) (observed (G.copyTests X α s σ u ρ) F)) :=
  testSet_dense _ (fun z _ _ => G.copyTests_mono z) (G.observed_countable hc)

/-- A hit in the first filter on the displayed dense set gives one
witness, whose moved restriction suffices at every placement. -/
theorem copy_witness (hG : G.Equivariant) (ha : G.Admissible F X α s σ)
    (hX : G.Local s X) (hu : ∀ z, s ≤ u z) (hXu : ∀ z, G.Local (u z) X)
    (hρ : ∀ i, G.Local s (ρ i))
    (met : ∃ d : Data Val, d ∈ F ∧
      d ∈ testSet (G.copyTests X α s σ u ρ) (observed (G.copyTests X α s σ u ρ) F)) :
    ∃ d : Data Val, d ∈ F ∧ ∀ (g : Γ) (F' : GenericFilter (Data Val)),
      G.onR g (G.restrict d s) ∈ F' →
      G.Admissible F' (g • X) α (G.onD g s) (g • σ) ∧
      (∀ z, G.RepresentsAt F X α s (u z) σ ↔
        G.RepresentsAt F' (g • X) α (G.onD g s) (G.onD g (u z)) (g • σ)) ∧
      (∀ i, EqFirst S F s (ρ i) σ ↔ EqFirst S F' (G.onD g s) (g • ρ i) (g • σ)) := by
  obtain ⟨d,hd,hread⟩ := one_witness (G.copyTests X α s σ u ρ)
    (fun z _ _ => G.copyTests_mono z) rfl met
  refine ⟨d,hd,?_⟩
  intro g F' hhit
  obtain ⟨E,hE,htrace⟩ := G.transfer_witness hhit
  have eq := hread E hE
  have hadm : G.Admissible E X α s σ := by
    rw [← G.observed_adm (u := u) (ρ := ρ),eq,G.observed_adm]
    exact ha
  refine ⟨(G.adm_iff_of_trace hG htrace hX σ).mp hadm,?_,?_⟩
  · intro z
    rw [← G.representsAt_iff hG htrace (X := X) rfl (hXu z) (hu z) ha.1,
      ← G.observed_rep (ρ := ρ),← G.observed_rep (ρ := ρ),eq]
  · intro i
    rw [← G.eq_iff_of_trace hG htrace (hρ i) ha.1]
    have he := Set.ext_iff.mp eq (Sum.inr (Sum.inr i))
    exact he.symm

end Geometry

end

end Halving.Locality
