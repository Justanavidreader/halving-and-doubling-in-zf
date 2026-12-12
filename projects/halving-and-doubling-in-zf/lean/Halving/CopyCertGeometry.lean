/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
The cone intersections of each inserted loop determine the two replacement tests. -/

import Halving.CodesRow
import Halving.LocalityTrace

open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes.Row

universe u w z

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}

/-- The two axes through the source, and the overlaps of the inserted copies.
The copied side is designated by `copyAxis`, so the same incidence requirements
describe both choices of coordinate in §6.1. -/
structure CopySide (a : Row F R m) (A : Type w) (root : D) where
  copyAxis : Set.Iic base → Set.Iic base
  keepAxis : Set.Iic base → Set.Iic base
  copy_le : ∀ {s}, a.scope ≤ s → a.scope ≤ copyAxis s
  keep_le : ∀ {s}, a.scope ≤ s → a.scope ≤ keepAxis s
  combine : ∀ {s}, a.scope ≤ s → Meets F.labels s.val (copyAxis s).val (keepAxis s).val
  source_root : a.scope.val ≤ root
  input_root : F.Local root a.input
  move : A → Motion h t
  source_le : ∀ i, a.scope.val ≤ F.onD (move i) a.scope.val
  fixes : ∀ i, move i ∈ F.root root
  kept : ∀ i {s}, a.scope ≤ s →
    Meets F.labels (F.onD (move i) (keepAxis s).val)
      (F.onD (move i) a.scope.val) (keepAxis s).val
  allowed : ∀ i {s}, a.scope ≤ s → copyAxis s ∈ a.J → (copyAxis s).val ≤ F.onD (move i) a.scope.val
  forbidden : ∀ i {s}, a.scope ≤ s → copyAxis s ∉ a.J →
    Meets F.labels root (F.onD (move i) a.scope.val) (copyAxis s).val
  pair : ∀ {i j}, i ≠ j →
    Meets F.labels root (F.onD (move i) a.scope.val) (F.onD (move j) a.scope.val)

/-- The two choices of coordinate, relative to the old supporting condition
and the marked condition that bounds the row's ideal. -/
structure ReplacementGeometry (a : Row F R m) (A₀ : Type w) (A₁ : Type z) where
  old : D
  base_le : base ≤ old
  local_old : F.Local old a.input
  indicesRoot : D
  markersRoot : D
  meets : Meets F.labels old indicesRoot markersRoot
  indices : CopySide a A₀ indicesRoot
  markers : CopySide a A₁ markersRoot
  pins : ∀ i, ∀ x ∈ L, (indices.move i).permI x = x
  keeps_indices : ∀ i, (markers.move i).permI = 1
  proper : (⟨base, le_rfl⟩ : Set.Iic base) ∉ a.J
  equivariant : F.Equivariant
  spin : ∀ g r, d (Motion.spin t g) r = r

end Halving.Codes.Row
