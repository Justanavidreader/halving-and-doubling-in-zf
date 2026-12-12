/- Paper reference: Halving-and-doubling.latex, §3.
Restriction of a data coordinate retains it only when all endpoints survive. -/

import Mathlib.SetTheory.Cardinal.Continuum
import Halving.LocalityRank
import Halving.CopyingConditions

/-!
# Locality geometry in the product

A coordinate of the first forcing can involve several labels. Restriction
keeps exactly the coordinates all of whose endpoints remain. In particular
an entry on one root index and one fresh marker is moved off the root.

The diagram hypotheses are the two consequences of the diagram construction
used by the locality argument, namely relabelling and finite amalgamation
over actual common subdiagrams. The assumptions on motions involve only
labels, without forcing predicates or names.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient Cardinal

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type}
  [Group Γ] [PartialOrder D]

abbrev Data (Val : ι → Type) := PartialAssignment Val

/-- Retain a coordinate iff *every* one of its endpoints stays. -/
def cut (endpts : ι → Set L) (X : Set L) (d : Data Val) : Data Val :=
  d.restrict {i | endpts i ⊆ X}

/-- The labels touched by a first-coordinate condition. -/
def foot (endpts : ι → Set L) (d : Data Val) : Set L :=
  ⋃ i ∈ d.dom, endpts i

theorem le_cut (endpts : ι → Set L) (X : Set L) (d : Data Val) :
    d ≤ cut endpts X d := d.le_restrict _

theorem foot_small {endpts : ι → Set L} (h : ∀ i, (endpts i).Countable)
    (d : Data Val) : #(foot endpts d) ≤ 𝔠 :=
  (Cardinal.mk_le_aleph0_iff.mpr
    (Set.Countable.biUnion d.countable_dom (fun i _ => h i))).trans
    aleph0_le_continuum

theorem foot_cut (endpts : ι → Set L) (X : Set L) (d : Data Val) :
    foot endpts (cut endpts X d) ⊆ X := by
  unfold foot cut
  rw [PartialAssignment.dom_restrict]
  exact Set.iUnion₂_subset fun _ hi => hi.2

theorem cut_cut (endpts : ι → Set L) {X Y : Set L} (h : X ⊆ Y) (d : Data Val) :
    cut endpts X (cut endpts Y d) = cut endpts X d := by
  apply PartialAssignment.ext
  intro i
  unfold cut
  by_cases hi : endpts i ⊆ X
  · rw [PartialAssignment.restrict_val_of_mem _ hi,
        PartialAssignment.restrict_val_of_mem _ (hi.trans h),
        PartialAssignment.restrict_val_of_mem _ hi]
  · rw [PartialAssignment.restrict_val_of_notMem _ hi,
        PartialAssignment.restrict_val_of_notMem _ hi]

theorem compatible_of_cut {endpts : ι → Set L} {X : Set L} {a b : Data Val}
    (overlap : foot endpts a ∩ foot endpts b ⊆ X) (extends_cut : a ≤ cut endpts X b) :
    Compatible a b := by
  apply (PartialAssignment.compatible_iff a b).mpr
  rintro i ⟨ha,hb⟩
  have hi : i ∈ {j | endpts j ⊆ X} := fun _ hx =>
    overlap ⟨Set.mem_iUnion₂.mpr ⟨i,ha,hx⟩,Set.mem_iUnion₂.mpr ⟨i,hb,hx⟩⟩
  have hd : i ∈ (cut endpts X b).dom := by
    rw [cut,PartialAssignment.dom_restrict]
    exact ⟨hb,hi⟩
  exact (PartialAssignment.agrees extends_cut hd).trans (b.restrict_val_of_mem hi)

/-- Pairwise compatibility suffices for three countable partial assignments.
An arbitrary witness for the first pair must first be trimmed to avoid
unwanted commitments outside their union. -/
theorem amalgamate_data {a b c : Data Val}
    (ab : Compatible a b) (ac : Compatible a c) (bc : Compatible b c) :
    ∃ d, d ≤ a ∧ d ≤ b ∧ d ≤ c := by
  obtain ⟨d,ha,hb⟩ := ab
  let e := d.restrict (a.dom ∪ b.dom)
  have ea : e ≤ a := by
    intro i x hi
    have mem : i ∈ a.dom ∪ b.dom := Or.inl (by simp [hi])
    exact (d.restrict_val_of_mem mem).trans (ha i x hi)
  have eb : e ≤ b := by
    intro i x hi
    have mem : i ∈ a.dom ∪ b.dom := Or.inr (by simp [hi])
    exact (d.restrict_val_of_mem mem).trans (hb i x hi)
  have ec : e.Compatible c := by
    apply (PartialAssignment.compatible_iff e c).mpr
    rintro i ⟨he,hc⟩
    unfold e at he
    rw [PartialAssignment.dom_restrict] at he
    rcases he.2 with h | h
    · exact (PartialAssignment.agrees ea h).trans
        ((PartialAssignment.compatible_iff a c).mp ac i ⟨h,hc⟩)
    · exact (PartialAssignment.agrees eb h).trans
        ((PartialAssignment.compatible_iff b c).mp bc i ⟨h,hc⟩)
  obtain ⟨f,hfe,hfc⟩ := ec
  exact ⟨f,hfe.trans ea,hfe.trans eb,hfc⟩

theorem small_union {X Y : Set L} (hx : #X ≤ 𝔠) (hy : #Y ≤ 𝔠) :
    #(X ∪ Y : Set L) ≤ 𝔠 :=
  (Cardinal.mk_union_le X Y).trans
    ((add_le_add hx hy).trans_eq (Cardinal.add_eq_self aleph0_le_continuum))

/-- The two diagrams meet in exactly a common subdiagram. The reverse
inclusion follows from contravariance of the label sets. -/
structure Meets (labels : D → Set L) (r s t : D) : Prop where
  left : s ≤ r
  right : t ≤ r
  overlap : labels s ∩ labels t ⊆ labels r

/-- Purely geometric requirements on the label motions. Here
`fix X` allows every motion fixing the labels of X with zero rotations
there. A member of this subgroup can have nonzero rotations elsewhere.
The placement clause extends prescribed placements on A and B while
keeping all remaining labels of V out of Y. -/
structure Motions (Γ L : Type u) [Group Γ] where
  perm : Γ →* Equiv.Perm L
  fix : Set L → Subgroup Γ
  anti : Antitone fix
  place : ∀ {C A B V Y : Set L}, C ⊆ A → C ⊆ B → A ⊆ V → B ⊆ V →
    #V ≤ 𝔠 → #Y ≤ 𝔠 → A ∩ B ⊆ C →
    ∀ {g h : Γ}, g ∈ fix C → h ∈ fix C → perm g '' A ∩ perm h '' B ⊆ C →
    ∃ k : Γ, g⁻¹ * k ∈ fix A ∧ h⁻¹ * k ∈ fix B ∧
      perm k '' V ∩ Y ⊆ perm g '' A ∪ perm h '' B

namespace Motions

theorem fresh (M : Motions Γ L) {A V Y : Set L} (h : A ⊆ V)
    (hv : #V ≤ 𝔠) (hy : #Y ≤ 𝔠) :
    ∃ k ∈ M.fix A, M.perm k '' V ∩ Y ⊆ A := by
  obtain ⟨k,hk,_,hm⟩ := M.place (C := A) (A := A) (B := A)
    Set.Subset.rfl Set.Subset.rfl h h hv hy Set.inter_subset_left
    (M.fix A).one_mem (M.fix A).one_mem (by simp)
  exact ⟨k,by simpa using hk,by simpa using hm⟩

end Motions

/-- Product geometry and the two support facts needed for symmetry.
The hypotheses refer to condition actions and subgroups only. -/
structure Geometry (S : SymmetricSystem.{u} (Data Val × D) Γ) (L : Type u) where
  motion : Motions Γ L
  labels : D → Set L
  endpts : ι → Set L
  small : ∀ r, #(labels r) ≤ 𝔠
  count : ∀ i, (endpts i).Countable
  anti : Antitone labels
  amalgamate : ∀ {w v₀ v₁ s₀ s₁ t},
    Meets labels s₀ w v₀ → Meets labels s₁ w v₁ → Meets labels t v₀ v₁ →
    ∃ z, z ≤ w ∧ z ≤ v₀ ∧ z ≤ v₁
  onD : Γ →* (D ≃o D)
  onR : Γ →* (Data Val ≃o Data Val)
  move : ∀ g d r, S.move g (d,r) = (onR g d, onD g r)
  labels_move : ∀ g r, labels (onD g r) = motion.perm g '' labels r
  foot_move : ∀ g d, foot endpts (onR g d) = motion.perm g '' foot endpts d
  cut_move : ∀ g X d, cut endpts (motion.perm g '' X) (onR g d) = onR g (cut endpts X d)
  fixedD : ∀ {g r}, g ∈ motion.fix (labels r) → onD g r = r
  fixedR : ∀ {g X}, g ∈ motion.fix X → ∀ d, onR g (cut endpts X d) = cut endpts X d
  rootSupport : ∀ r, RootSupport S (motion.fix (labels r))
  openTrigger : ∀ d r, OpenCondition S (cut endpts (labels r) d, r)

variable {S : SymmetricSystem.{u} (Data Val × D) Γ}

namespace Geometry

variable (G : Geometry S L) {r s t : D}

abbrev root (r : D) := G.motion.fix (G.labels r)

def Local (r : D) (σ : S.Name) : Prop := ∀ g ∈ G.root r, g • σ = σ

abbrev restrict (d : Data Val) (r : D) := cut G.endpts (G.labels r) d

abbrev trigger (d : Data Val) (r : D) := (G.restrict d r, r)

abbrev used (p : Data Val × D) := G.labels p.2 ∪ foot G.endpts p.1

theorem used_small (p : Data Val × D) : #(G.used p) ≤ 𝔠 :=
  small_union (G.small _) (foot_small G.count _)

theorem root_mono (h : s ≤ r) : G.root s ≤ G.root r :=
  G.motion.anti (G.anti h)

theorem local_mono {σ : S.Name} (h : s ≤ r) (hσ : G.Local r σ) :
    G.Local s σ := fun g hg => hσ g (G.root_mono h hg)

theorem agreeD {g k : Γ} (h : g⁻¹ * k ∈ G.root r) :
    G.onD k r = G.onD g r := by
  have he := G.fixedD h
  calc
    _ = G.onD (g * (g⁻¹ * k)) r := by rw [mul_inv_cancel_left]
    _ = G.onD g (G.onD (g⁻¹ * k) r) := by rw [map_mul]; rfl
    _ = _ := by rw [he]

theorem agreeR {g k : Γ} (h : g⁻¹ * k ∈ G.root r) (d : Data Val) :
    G.onR k (G.restrict d r) = G.onR g (G.restrict d r) := by
  have he := G.fixedR h d
  calc
    _ = G.onR (g * (g⁻¹ * k)) (G.restrict d r) := by rw [mul_inv_cancel_left]
    _ = G.onR g (G.onR (g⁻¹ * k) (G.restrict d r)) := by rw [map_mul]; rfl
    _ = _ := congrArg (G.onR g) he

theorem agreeName {g k : Γ} {σ : S.Name} (hσ : G.Local r σ)
    (h : g⁻¹ * k ∈ G.root r) : k • σ = g • σ := by
  simpa only [← mul_smul,mul_inv_cancel_left] using congrArg (g • ·) (hσ _ h)

theorem amalgamate_two (h : Meets G.labels r s t) : Compatible s t := by
  obtain ⟨z,hzs,hzt,_⟩ := G.amalgamate h h
    (show Meets G.labels t t t from ⟨le_rfl,le_rfl,Set.inter_subset_left⟩)
  exact ⟨z,hzs,hzt⟩

end Geometry

end

end Halving.Locality
