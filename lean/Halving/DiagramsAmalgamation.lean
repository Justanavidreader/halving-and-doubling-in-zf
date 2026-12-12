/- Paper reference: Halving-and-doubling.latex, §2, Lemma 2(2).
Compatible labelled overlaps are filled to produce common strengthenings. -/

import Halving.DiagramsMerge
import Halving.LocalityGeometry
import Halving.MarkerGeometry

/-!
# Amalgamation and density in the diagram forcing

A product condition has two independent coordinates. Labels are tagged by
the side, so the pairwise overlap condition projects to each side separately.
The existence of a common strengthening is proved using the finite merger
theorem and the filling construction.
-/

namespace Halving.Diagrams.Levels

open Halving.Locality Halving.Support
open scoped Cardinal

universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

namespace Condition

variable {r s w : C.Condition h}

/-- Three compatible prescriptions can be filled at any higher level. -/
theorem merge_three_at (sm : C.SmallArrows 𝔠) (pool : Supplies h) (m : C.HasMergers)
    (a : Fits r s) (b : Fits r w) (c : Fits s w) (H : ℕ)
    (hr : height r < H) (hs : height s < H) (hw : height w < H) :
    ∃ d : C.Diagram h, d.level = H ∧ (d : C.Condition h) ≤ r ∧
      (d : C.Condition h) ≤ s ∧ (d : C.Condition h) ≤ w := by
  let U := ({r,s,w} : Set (C.Condition h))
  have finite : U.Finite := by simp [U]
  let := finite.to_subtype
  have fits : ∀ i j : U, Fits i.val j.val := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact fits_refl _ | exact a | exact b | exact c | exact a.symm |
        exact b.symm | exact c.symm
  have high (i : U) : height i.val < H := by
    obtain ⟨i, hi⟩ := i
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  obtain ⟨d, hd, he⟩ := merge_at (fun i : U => i.val) sm pool m fits H high
  exact ⟨d, hd, he ⟨r, by simp [U]⟩, he ⟨s, by simp [U]⟩, he ⟨w, by simp [U]⟩⟩

theorem merge_three (sm : C.SmallArrows 𝔠) (pool : Supplies h) (m : C.HasMergers)
    (a : Fits r s) (b : Fits r w) (c : Fits s w) :
    ∃ d, d ≤ r ∧ d ≤ s ∧ d ≤ w := by
  obtain ⟨d, _, e⟩ := merge_three_at sm pool m a b c
    (height r + height s + height w + 1) (by omega) (by omega) (by omega)
  exact ⟨d, e⟩

/-- Prescribed labels are first put into a separate diagram one level below
the requested height. They are then amalgamated with the original condition. -/
theorem cover_at (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (pool : Supplies h)
    (m : C.HasMergers) (A : Set I) (ha : #A ≤ 𝔠) (p : C.Condition h)
    (H : ℕ) (hp : height p < H) (high : ∀ i ∈ A, h i + 1 < H) :
    ∃ q : C.Diagram h, q.level = H ∧ (q : C.Condition h) ≤ p ∧ A ⊆ q.labels := by
  have smallA : #((A \ labels p) : Set I) ≤ 𝔠 :=
    (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans ha
  have apart : Disjoint (A \ labels p) (labels p) :=
    Set.disjoint_left.mpr (fun _ hi => hi.2)
  obtain ⟨s, hs, cover, disj⟩ :=
    disjoint_cover sm many pool (small sm p) smallA apart (H := H - 1)
      (fun i hi => by have := high i hi.1; omega)
  have e : Fits (s : C.Condition h) p := fits_disjoint disj
  have h' : height (s : C.Condition h) < H := by
    change s.level < H
    omega
  obtain ⟨q, hq, qs, qp, _⟩ := merge_three_at sm pool m e e (fits_refl p) H h' hp hp
  refine ⟨q, hq, qp, fun i hi => ?_⟩
  by_cases e : i ∈ labels p
  · exact labels_anti qp e
  · exact labels_anti qs (cover ⟨hi,e⟩)

theorem cover (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (pool : Supplies h)
    (m : C.HasMergers) (A : Set I) (ha : #A ≤ 𝔠) (high : ∃ n, ∀ i ∈ A, h i ≤ n)
    (p : C.Condition h) : ∃ q ≤ p, A ⊆ labels q := by
  obtain ⟨n, hn⟩ := high
  obtain ⟨q, _, hq, e⟩ := cover_at sm many pool m A ha p
    (height p + n + 2) (by omega) (fun i hi => by have := hn i hi; omega)
  exact ⟨q, hq, e⟩

end Condition

theorem pair_intersect (joins : C.HasJoins) {v s z : C.Pair h t} (vs : v ≤ s) (vz : v ≤ z) :
    ∃ r, Joins s z r ∧ Meets C.labels r s z := by
  obtain ⟨x, a, ex⟩ := Condition.intersect joins vs.1 vz.1
  obtain ⟨y, b, ey⟩ := Condition.intersect joins vs.2 vz.2
  have j : Joins s z (x,y) :=
    ⟨⟨a.left,b.left⟩, ⟨a.right,b.right⟩,
      fun _ u w => ⟨a.least u.1 w.1, b.least u.2 w.2⟩⟩
  refine ⟨_, j, j.left, j.right, ?_⟩
  rintro (i | k) he
  · rw [C.inl_mem_labels]
    exact ex ▸ (show i ∈ Condition.labels s.1 ∩ Condition.labels z.1 from
      ⟨(C.inl_mem_labels s i).mp he.1, (C.inl_mem_labels z i).mp he.2⟩)
  · rw [C.inr_mem_labels]
    exact ey ▸ (show k ∈ Condition.labels s.2 ∩ Condition.labels z.2 from
      ⟨(C.inr_mem_labels s k).mp he.1, (C.inr_mem_labels z k).mp he.2⟩)

theorem inCone (joins : C.HasJoins) (base : C.Pair h t)
    {v s z : C.Pair h t} (vs : v ≤ s) (vz : v ≤ z) (sb : s ≤ base) (zb : z ≤ base) :
    ∃ r, r ≤ base ∧ Meets C.labels r s z := by
  obtain ⟨r, a, b⟩ := pair_intersect joins vs vz
  exact ⟨r, a.least sb zb, b⟩

theorem fits_left {r s z : C.Pair h t} (e : Meets C.labels r s z) :
    Condition.Fits s.1 z.1 :=
  ⟨r.1, e.left.1, e.right.1, fun i hi => (C.inl_mem_labels r i).mp
    (e.overlap ⟨(C.inl_mem_labels s i).mpr hi.1, (C.inl_mem_labels z i).mpr hi.2⟩)⟩

theorem fits_right {r s z : C.Pair h t} (e : Meets C.labels r s z) :
    Condition.Fits s.2 z.2 :=
  ⟨r.2, e.left.2, e.right.2, fun i hi => (C.inr_mem_labels r i).mp
    (e.overlap ⟨(C.inr_mem_labels s i).mpr hi.1, (C.inr_mem_labels z i).mpr hi.2⟩)⟩

/-- The three-diagram amalgamation used by the locality calculation. -/
theorem amalgamate (sm : C.SmallArrows 𝔠) (m : C.HasMergers)
    (hi : Supplies h) (hs : Supplies t) {w v₀ v₁ s₀ s₁ z : C.Pair h t}
    (a : Meets C.labels s₀ w v₀) (b : Meets C.labels s₁ w v₁) (c : Meets C.labels z v₀ v₁) :
    ∃ y, y ≤ w ∧ y ≤ v₀ ∧ y ≤ v₁ := by
  obtain ⟨x, xa, xb, xc⟩ :=
    Condition.merge_three sm hi m (fits_left a) (fits_left b) (fits_left c)
  obtain ⟨y, ya, yb, yc⟩ :=
    Condition.merge_three sm hs m (fits_right a) (fits_right b) (fits_right c)
  exact ⟨(x,y), ⟨xa,ya⟩, ⟨xb,yb⟩, ⟨xc,yc⟩⟩

/-- Synchronized levels can be required when covering all the given labels. -/
theorem pair_cover (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (m : C.HasMergers)
    (hi : Supplies h) (hs : Supplies t) (A : Set (I ⊕ J)) (ha : #A ≤ 𝔠)
    (bound : ∃ n, ∀ x ∈ A, level h t x ≤ n) (p : C.Pair h t) :
    ∃ (r : C.Diagram h) (s : C.Diagram t), r.level = s.level ∧
      ((r,s) : C.Pair h t) ≤ p ∧ A ⊆ C.labels ((r,s) : C.Pair h t) := by
  have left : #(Sum.inl ⁻¹' A) ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective (f := fun i : Sum.inl ⁻¹' A => (⟨Sum.inl i.val, i.property⟩ : A))
      (fun _ _ e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))).trans ha
  have right : #(Sum.inr ⁻¹' A) ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective (f := fun j : Sum.inr ⁻¹' A => (⟨Sum.inr j.val, j.property⟩ : A))
      (fun _ _ e => Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))).trans ha
  obtain ⟨n, hn⟩ := bound
  let H := Condition.height p.1 + Condition.height p.2 + n + 2
  obtain ⟨r, hr, rp, a⟩ := Condition.cover_at sm many hi m _ left p.1 H (by unfold H; omega)
    (fun i hi => by have e : h i ≤ n := hn (Sum.inl i) hi; unfold H; omega)
  obtain ⟨s, hs, sp, b⟩ := Condition.cover_at sm many hs m _ right p.2 H (by unfold H; omega)
    (fun j hj => by have e : t j ≤ n := hn (Sum.inr j) hj; unfold H; omega)
  refine ⟨r, s, hr.trans hs.symm, ⟨rp, sp⟩, ?_⟩
  rintro (i | j) e
  · exact (C.inl_mem_labels _ _).mpr (a e)
  · exact (C.inr_mem_labels _ _).mpr (b e)

theorem cover (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (m : C.HasMergers)
    (hi : Supplies h) (hs : Supplies t) (A : Set (I ⊕ J)) (ha : #A ≤ 𝔠)
    (bound : ∃ n, ∀ x ∈ A, level h t x ≤ n) (p : C.Pair h t) :
    ∃ q ≤ p, A ⊆ C.labels q := by
  obtain ⟨r, s, _, rp, a⟩ := pair_cover sm many m hi hs A ha bound p
  exact ⟨(r,s), rp, a⟩


/-- If a permutation fixes a common subdiagram and moves all the other
labels off the original diagram, the two diagrams can be merged. -/
theorem Condition.rename_fits {r q : C.Condition t} (rq : r ≤ q)
    (π : Equiv.Perm J) (hp : ∀ j, t (π j) = t j)
    (fixed : ∀ j ∈ Condition.labels q, π j = j)
    (away : ∀ j ∈ Condition.labels r, π j ∈ Condition.labels r → j ∈ Condition.labels q) :
    Condition.Fits r (Condition.rename C π hp r) := by
  have e : Condition.rename C π hp q = q :=
    ((Condition.rename_eq π 1 hp (fun _ => rfl) q).mpr fixed).trans (Condition.rename_one q)
  refine ⟨q, rq, ((Condition.rename C π hp).monotone rq).trans e.le, ?_⟩
  rw [Condition.labels_move]
  rintro _ ⟨h, j, hj, rfl⟩
  have a := away j hj h
  exact (fixed j a).symm ▸ a

/-- The marker properties for the actual two-coordinate poset. -/
def markerGeometry (h : I → ℕ) (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠)
    (m : C.HasMergers) (pool : Supplies t) :
    Halving.Forcing.MarkerGeometry (C.onD h t) where
  labels r := Condition.labels r.2
  small r := Condition.small sm r.2
  bounded r := Condition.bounded r.2
  cover A ha bound p := by
    obtain ⟨q, a, b⟩ := Condition.cover sm many pool m A ha bound p.2
    exact ⟨(p.1,q), ⟨le_rfl,a⟩, b⟩
  amalgamate r q rq g hi fixed away := by
    have a := Condition.rename_fits rq.2 g.permS g.levelS fixed away
    obtain ⟨z, b, c, _⟩ := Condition.merge_three sm pool m a a (Condition.fits_refl _)
    have e : Condition.rename C g.permI g.levelI r.1 = r.1 := by
      exact ((Condition.rename_eq _ 1 g.levelI (fun _ => rfl) r.1).mpr
        (fun i _ => congrArg (fun π : Equiv.Perm I => π i) hi)).trans (Condition.rename_one r.1)
    exact ⟨(r.1,z), ⟨le_rfl,b⟩, ⟨e.ge,c⟩⟩

end Halving.Diagrams.Levels
