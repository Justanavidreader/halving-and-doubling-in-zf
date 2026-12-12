/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
A single local witness is translated using the endpoint geometry of the product. -/

import Halving.Copying
import Halving.LocalityDecision

/-!
# Translating a single witness in the product forcing

Use the same geometry and root subgroups as the local decision lemma.
A copy on one side leaves the entire other side fixed. It is enough to
specify intersections of *label* ranges. The endpoint rule then handles
mixed table entries as well as bit assignments.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Halving.Locality.Geometry

universe u w
variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {A : Type w}

/-- The restrictions of the moved copies all equal the same old data.
Every off-root assignment is fresh in the other copies, including each
entry with one fresh endpoint and one endpoint on the common side. -/
theorem independent_copies {r base : D} (hb : r ≤ base)
    (g : A → Γ) (fix : ∀ i, g i ∈ G.root base)
    (overlap : ∀ i j, i ≠ j →
      G.labels (G.onD (g i) r) ∩ G.labels (G.onD (g j) r) ⊆ G.labels base)
    (d : Data Val) :
    Copying.Independent {c | G.endpts c ⊆ G.labels base} (G.restrict d base)
      (fun i ↦ G.onR (g i) (G.restrict d r)) := by
  constructor
  · intro i
    exact (G.cut_root (fix i) (G.restrict d r)).trans (cut_cut G.endpts (G.anti hb) d)
  · have local_dom (i : A) (c : ι)
        (hc : c ∈ (G.onR (g i) (G.restrict d r)).dom) :
        G.endpts c ⊆ G.labels (G.onD (g i) r) := by
      intro l hl
      have hf : l ∈ foot G.endpts (G.onR (g i) (G.restrict d r)) :=
        Set.mem_iUnion₂.mpr ⟨c, hc, hl⟩
      rw [G.foot_move] at hf
      rw [G.labels_move]
      exact Set.image_mono (foot_cut G.endpts (G.labels r) d) hf
    intro i j hne
    apply Set.disjoint_left.mpr
    intro c hi hj
    exact hi.2 fun l hl ↦ overlap i j hne ⟨local_dom i c hi.1 hl, local_dom j c hj.1 hl⟩

/-- Ground density in the convention of the forcing quotient. -/
theorem copies_dense [Uncountable A] {r base : D} (hb : r ≤ base)
    (g : A → Γ) (fix : ∀ i, g i ∈ G.root base)
    (overlap : ∀ i j, i ≠ j →
      G.labels (G.onD (g i) r) ∩ G.labels (G.onD (g j) r) ⊆ G.labels base)
    (d : Data Val) (n : ℕ) :
    ForcingQuotient.Dense (Copying.hitSet (G.restrict d base)
      (fun i ↦ G.onR (g i) (G.restrict d r)) n) :=
  (G.independent_copies hb g fix overlap d).dense n

/-- Any first filter through the original condition which meets the
countable family of ground dense sets sees infinitely many placements. -/
theorem infinite_copies [Uncountable A] {r base : D} (hb : r ≤ base)
    (g : A → Γ) (fix : ∀ i, g i ∈ G.root base)
    (overlap : ∀ i j, i ≠ j →
      G.labels (G.onD (g i) r) ∩ G.labels (G.onD (g j) r) ⊆ G.labels base)
    {F : ForcingQuotient.GenericFilter (Data Val)} {d : Data Val} (hd : d ∈ F)
    (meet : ∀ n,
      let H := Copying.hitSet (G.restrict d base) (fun i ↦ G.onR (g i) (G.restrict d r)) n
      ForcingQuotient.Dense H → ∃ p : Data Val, p ∈ F ∧ p ∈ H) :
    Set.Infinite {i | G.onR (g i) (G.restrict d r) ∈ F} := by
  have h : Copying.Meets F (G.restrict d base)
      (fun i ↦ G.onR (g i) (G.restrict d r)) :=
    fun n ↦ meet n (G.copies_dense hb g fix overlap d n)
  exact h.infinite (F.lower (le_cut G.endpts (G.labels base) d) hd)

end Halving.Locality.Geometry
