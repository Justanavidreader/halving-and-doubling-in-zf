/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Both coordinate orientations admit placements fixing the other side. -/

import Halving.CopyingStage
import Halving.LocalityStage

open scoped Cardinal

/-!
# Placements of an actual family of probes

Each of the two coordinate orders is handled here, using the chart in
which the side to be copied is first. The other side is fixed pointwise,
even at all the weaker positions tested by the witness.
-/

namespace Halving.Copying.Probes

open Halving.Diagrams Halving.Diagrams.Levels Halving.Support Halving.Locality

noncomputable section
universe u w

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}
  {A : Type w} {r : C.Diagram h} (P : Probes r A)

/-- The choices required are all ground choices on sets. -/
structure Relabelling where
  perm : A → Equiv.Perm I
  grade : ∀ i x, h (perm i x) = h x
  place : ∀ i, r.rename (perm i) (grade i) = P.copy i
  fixes : ∀ i, ∀ x ∈ (r.sub P.b).labels, perm i x = x

def relabelling (small : C.SmallArrows 𝔠) (large : LargeLevels h) : P.Relabelling := by
  have H (i : A) := place_loop small large r P.b (P.loop i) (P.fix i)
  choose π grade place fixes using H
  exact ⟨π,grade,place,fixes⟩

namespace Relabelling

variable {P} (M : P.Relabelling)

/-- Move only the index labels. -/
def indexMotion (t : J → ℕ) (i : A) : Motion h t :=
  Motion.relabel (M.perm i) 1 (M.grade i) (fun _ ↦ rfl)

/-- Move only the marker labels. -/
def markerMotion (t : J → ℕ) (i : A) : Motion t h :=
  Motion.relabel 1 (M.perm i) (fun _ ↦ rfl) (M.grade i)

theorem index_move (i : A) (y : C.Condition t) :
    C.onD h t (M.indexMotion t i) (r,y) = ((P.copy i : C.Condition h),y) := by
  apply Prod.ext
  · exact congrArg (fun z : C.Diagram h ↦ (z : C.Condition h)) (M.place i)
  · exact Condition.rename_one y

theorem marker_move (i : A) (y : C.Condition t) :
    C.onD t h (M.markerMotion t i) (y,r) = (y,(P.copy i : C.Condition h)) := by
  apply Prod.ext
  · exact Condition.rename_one y
  · exact congrArg (fun z : C.Diagram h ↦ (z : C.Condition h)) (M.place i)

theorem index_fix (i : A) (y : C.Condition t) :
    M.indexMotion t i ∈ Fix h t (C.labels (P.base,y)) := by
  apply mem_Fix.mpr
  refine ⟨?_,fun _ _ ↦ rfl⟩
  rintro (x|x) hx
  · exact congrArg Sum.inl (M.fixes i x ((C.inl_mem_labels _ x).mp hx))
  · rfl

theorem marker_fix (i : A) (y : C.Condition t) :
    M.markerMotion t i ∈ Fix t h (C.labels (y,P.base)) := by
  apply mem_Fix.mpr
  refine ⟨?_,fun _ _ ↦ rfl⟩
  rintro (x|x) hx
  · rfl
  · exact congrArg Sum.inr (M.fixes i x ((C.inr_mem_labels _ x).mp hx))

end Relabelling

theorem index_overlap {i j : A} (hne : i ≠ j) (y : C.Condition t) :
    C.labels ((P.copy i : C.Condition h),y) ∩ C.labels ((P.copy j : C.Condition h),y) ⊆ C.labels (P.base,y) := by
  rintro (x|x) ⟨hi,hj⟩
  · apply (C.inl_mem_labels _ x).mpr
    have hx : x ∈ (P.copy i).labels ∩ (P.copy j).labels :=
      ⟨(C.inl_mem_labels _ x).mp hi,(C.inl_mem_labels _ x).mp hj⟩
    rw [P.overlap hne] at hx
    exact hx
  · simp only [C.inr_mem_labels] at hi ⊢
    exact hi

theorem marker_overlap {i j : A} (hne : i ≠ j) (y : C.Condition t) :
    C.labels (y,(P.copy i : C.Condition h)) ∩ C.labels (y,(P.copy j : C.Condition h)) ⊆ C.labels (y,P.base) := by
  rintro (x|x) ⟨hi,hj⟩
  · simp only [C.inl_mem_labels] at hi ⊢
    exact hi
  · apply (C.inr_mem_labels _ x).mpr
    have hx : x ∈ (P.copy i).labels ∩ (P.copy j).labels :=
      ⟨(C.inr_mem_labels _ x).mp hi,(C.inr_mem_labels _ x).mp hj⟩
    rw [P.overlap hne] at hx
    exact hx

variable {B : Type u} {p' : C.Condition t} {r' q' : Set.Iic p'}
  {G : Geometry (system (Motion.sumProductAction B (C.onD h t))) (I ⊕ J)}

theorem index_placements (M : P.Relabelling)
    (Z : StageChart G (Set.Iic P.base) (Set.Iic p'))
    (chart : ∀ x y, Z.pos (x,y) = (x.val,y.val))
    (move : G.onD = C.onD h t) (labels : G.labels = C.labels)
    (fix : ∀ d, Fix h t (C.labels d) ≤ G.root d)
    (joins : C.HasJoins) (le : r' ≤ q') (L : Set (Set.Iic (P.marked,q'))) :
    Z.Placements (P.stage joins Z.names.system le L) (M.indexMotion t) := by
  constructor
  · intro i
    apply fix
    change M.indexMotion t i ∈ Fix h t (C.labels (Z.pos (P.old,r')))
    rw [chart]
    exact M.index_fix i r'.val
  · intro i y _ _
    change G.onD _ (Z.pos (P.start,y)) = Z.pos (P.placed i,y)
    rw [move,chart,chart]
    exact M.index_move i y.val
  · intro i j hne
    change G.labels (Z.pos (P.placed i,r')) ∩ G.labels (Z.pos (P.placed j,r')) ⊆
      G.labels (Z.pos (P.old,r'))
    rw [labels,chart,chart,chart]
    exact P.index_overlap hne r'.val

theorem marker_placements {G' : Geometry (system (Motion.sumProductAction B
      (C.onD t h))) (J ⊕ I)} (M : P.Relabelling)
    (Z : StageChart G' (Set.Iic P.base) (Set.Iic p'))
    (chart : ∀ x y, Z.pos (x,y) = (y.val,x.val))
    (move : G'.onD = C.onD t h) (labels : G'.labels = C.labels)
    (fix : ∀ d, Fix t h (C.labels d) ≤ G'.root d)
    (joins : C.HasJoins) (le : r' ≤ q') (L : Set (Set.Iic (P.marked,q'))) :
    Z.Placements (P.stage joins Z.names.system le L) (M.markerMotion t) := by
  constructor
  · intro i
    apply fix
    change M.markerMotion t i ∈ Fix t h (C.labels (Z.pos (P.old,r')))
    rw [chart]
    exact M.marker_fix i r'.val
  · intro i y _ _
    change G'.onD _ (Z.pos (P.start,y)) = Z.pos (P.placed i,y)
    rw [move,chart,chart]
    exact M.marker_move i y.val
  · intro i j hne
    change G'.labels (Z.pos (P.placed i,r')) ∩ G'.labels (Z.pos (P.placed j,r')) ⊆
      G'.labels (Z.pos (P.old,r'))
    rw [labels,chart,chart,chart]
    exact P.marker_overlap hne r'.val

end
end Halving.Copying.Probes
