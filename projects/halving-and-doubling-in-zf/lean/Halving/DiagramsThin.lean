/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Compatible loop families stay countable through an arbitrarily large successor stage. -/

import Halving.DiagramsInsertion
import Halving.DiagramsMerger

/-!
# Countability at an arbitrarily large successor stage

A pairwise compatible family of loops is enough. In one insertion,
all members of positive depth have the same first letter. Cancelling
that letter leaves a family with a common bound, even when the original
bound is old. We can therefore count the members of any fixed finite depth
by induction. This proof places no size bound on the old category.
-/

namespace Halving.Diagrams.Levels

universe u

variable {C : Levels.{u}} {h i j k H : ℕ}

/-- Positions are pairwise compatible by continuations which stay loops. -/
def Loops (U : Set (C.Arrow h)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ w, x ≤ w ∧ y ≤ w ∧ w.dst = h

def Thin (C : Levels.{u}) : Prop :=
  ∀ ⦃h⦄ (a : C.Arrow h) (U : Set (C.Arrow h)), (∀ x ∈ U, x ≤ a) → Loops U → U.Countable

theorem Loops.level {U : Set (C.Arrow h)} (L : Loops U) {x} (hx : x ∈ U) :
    x.dst = h := by
  obtain ⟨w, hw, _, he⟩ := L x hx x hx
  exact C.loop_prefix hw he

theorem Loops.mono {U V : Set (C.Arrow h)} (L : Loops U) (sub : V ⊆ U) : Loops V :=
  fun x hx y hy => L x (sub hx) y (sub hy)

theorem Plan.merged_thin {J : Type u} {q : J → ℕ} (D : C.Plan q)
    (high : ∀ s, q s < H) (thin : C.Thin) : (D.merged high).Thin := by
  intro h t U bounded L
  let V : Set (C.Arrow h) := {x | D.includeOld high x ∈ U}
  have cv : V.Countable := by
    refine thin (D.shadow high t) V (fun x hx => (D.old_le high x t).mp (bounded _ hx)) ?_
    intro x hx y hy
    obtain ⟨w, hw, hw', he⟩ := L _ hx _ hy
    refine ⟨D.shadow high w, (D.old_le high x w).mp hw, (D.old_le high y w).mp hw', ?_⟩
    rcases w with ⟨r, w⟩
    cases w with
    | old _ => exact he
    | fresh u s =>
      have hn : r < h := (D.low high s).trans_le (C.down u)
      exact (hn.ne he).elim
  refine (cv.image (D.includeOld high)).mono ?_
  rintro ⟨r, w⟩ hw
  have he := L.level hw
  cases w with
  | old u => exact ⟨Arrow.mk r u, hw, rfl⟩
  | fresh u s => exact (((D.low high s).trans_le (C.down u)).ne he).elim

namespace Path

noncomputable section

variable {a : C.Hom H (k + 1)} (P : Path a) (e : C.Hom (k + 1) k)

theorem old_bounded (t : (P.expanded e).Arrow h) :
    ∃ g : C.Arrow h, ∀ u, P.includeOld e u ≤ t → u ≤ g := by
  rcases P.decompose e t with ⟨u, rfl⟩ | ⟨s, _, hs, _⟩
  · exact ⟨u, fun _ hu => (P.old_le_iff e).mp hu⟩
  · exact ⟨Arrow.mk (k+1) (P.margin s),
      fun u hu => P.divisors_bound s ((P.head_divisors e hs u).mp hu)⟩

theorem old_thin (thin : C.Thin) (t : (P.expanded e).Arrow h)
    {U : Set ((P.expanded e).Arrow h)} (bounded : ∀ x ∈ U, x ≤ t)
    (L : Loops U) (old : ∀ x ∈ U, P.IsOld e x) : U.Countable := by
  let V : Set (C.Arrow h) := {x | P.includeOld e x ∈ U}
  obtain ⟨g, hg⟩ := P.old_bounded e t
  have cv : V.Countable := by
    refine thin g V (fun x hx => hg x (bounded _ hx)) ?_
    intro x hx y hy
    obtain ⟨w, hw, hw', he⟩ := L _ hx _ hy
    obtain ⟨z, hxz, hyz, hzw⟩ := P.old_intersection e hw hw'
    exact ⟨z, hxz, hyz, (P.expanded e).loop_prefix hzw he⟩
  refine (cv.image (P.includeOld e)).mono ?_
  intro z hz
  obtain ⟨u, rfl⟩ := old z hz
  exact ⟨u, hz, rfl⟩

/-- Any loop extension still belongs to the original block. -/
theorem loop_extension {x w : (P.expanded e).Arrow h} {s : P.Letter h}
    (hs : P.Head e x s) (hxw : x ≤ w) (hw : w.dst = h) : P.Head e w s := by
  rcases P.head_extension e hs hxw with h₁ | ⟨u, rfl⟩
  · exact h₁
  · exact ((lt_of_le_of_lt (C.down u.val) (P.exit_not_loop s)).ne hw).elim

theorem same_letter {x y : (P.expanded e).Arrow h} {s t : P.Letter h}
    {U : Set ((P.expanded e).Arrow h)} (L : Loops U)
    (hx : x ∈ U) (hy : y ∈ U) (hs : P.Head e x s) (ht : P.Head e y t) : s = t := by
  obtain ⟨w, hw, hw', he⟩ := L x hx y hy
  exact P.head_unique e (P.loop_extension e hs hw he) (P.loop_extension e ht hw' he)

/-- Once the common first letter is known the common bound factors
through it, even if cancellation of the letter produced an old bound. -/
theorem tail_bounded {s : P.Letter h} {x t : (P.expanded e).Arrow h}
    (hx : x ≤ t) (hs : P.Head e x s) : ∃ y, P.push e s y = t := by
  rcases P.decompose e x with h₁ | ⟨u, z, hu, rfl, _⟩
  · exact (P.head_new e hs h₁).elim
  · have he := P.head_unique e hs hu
    subst u
    exact (P.expanded e).front_of_le (((P.expanded e).le_front (P.single e s) z).trans hx)

theorem tail_loops (s : P.Letter h) {U : Set ((P.expanded e).Arrow h)}
    (L : Loops U) : Loops {y | P.push e s y ∈ U} := by
  intro x hx y hy
  obtain ⟨w, hw, hw', he⟩ := L _ hx _ hy
  obtain ⟨v, rfl⟩ := (P.expanded e).front_of_le
    (((P.expanded e).le_front (P.single e s) x).trans hw)
  refine ⟨v, (P.push_le_iff e s).mp hw, (P.push_le_iff e s).mp hw', ?_⟩
  have he' : v.dst = h := he
  exact le_antisymm ((P.expanded e).down v.val) ((P.source_le s).trans_eq he'.symm)

theorem depth_thin (thin : C.Thin) (n : ℕ) (t : (P.expanded e).Arrow h)
    (U : Set ((P.expanded e).Arrow h)) (bounded : ∀ x ∈ U, x ≤ t)
    (L : Loops U) (depth_n : ∀ x ∈ U, P.depth e x = n) : U.Countable := by
  induction n generalizing h with
  | zero =>
    refine P.old_thin e thin t bounded L ?_
    intro x hx
    rcases P.decompose e x with ho | ⟨_, _, _, _, hd⟩
    · exact ho
    · exact ((Nat.succ_ne_zero _) (hd.symm.trans (depth_n x hx))).elim
  | succ n ih =>
    have fresh (x) (hx : x ∈ U) :
        ∃ s : P.Letter h, ∃ y : (P.expanded e).Arrow H,
          P.Head e x s ∧ x = P.push e s y ∧ P.depth e y = n := by
      rcases P.decompose e x with ⟨u, rfl⟩ | ⟨s, y, hs, he, hd⟩
      · exact ((Nat.succ_ne_zero _) (depth_n _ hx).symm).elim
      · exact ⟨s, y, hs, he, Nat.succ.inj (hd.symm.trans (depth_n _ hx))⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Set.countable_empty
    obtain ⟨s, _, hs, _⟩ := fresh x hx
    obtain ⟨g, hg⟩ := P.tail_bounded e (bounded x hx) hs
    let V := {y | P.push e s y ∈ U ∧ P.depth e y = n}
    have bound (y) (hy : y ∈ V) : y ≤ g :=
      (P.push_le_iff e s).mp ((bounded _ hy.1).trans_eq hg.symm)
    have cv := ih g V bound ((P.tail_loops e s L).mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
    refine (cv.image (P.push e s)).mono ?_
    intro z hz
    obtain ⟨s', y, hs', he, hd⟩ := fresh z hz
    have eq := P.same_letter e L hx hz hs hs'
    subst s'
    exact ⟨y, ⟨he ▸ hz, hd⟩, he.symm⟩

theorem expanded_thin (thin : C.Thin) : (P.expanded e).Thin := by
  intro h t U bounded L
  let V (n) := {x | x ∈ U ∧ P.depth e x = n}
  have small (n : ℕ) : (V n).Countable :=
    P.depth_thin e thin n t (V n) (fun x hx => bounded x hx.1)
      (L.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  exact (Set.countable_iUnion (t := V) small).mono (fun x hx =>
    (Set.mem_iUnion (s := V)).mpr ⟨P.depth e x, hx, rfl⟩)

end
end Path
end Halving.Diagrams.Levels
