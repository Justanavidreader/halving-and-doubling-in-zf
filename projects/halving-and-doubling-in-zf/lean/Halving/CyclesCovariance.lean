/- Paper reference: Halving-and-doubling.latex, §3.
Site and marker supports are transported between presentations of the generic data. -/

import Halving.CyclesTable
import Halving.CyclesWitness

/-!
# The site and marker supports in coordinates

All identities involving a motion compare *different presentations* of the
generic data. For instance, fixing a marker retains the set it marks after
simultaneously relabelling the points and changing the incidence table.
-/

namespace Halving.Cycles

open Halving.Support
noncomputable section
universe u v w

variable {I : Type u} {S : Type v} {L : Type w} {h : I → ℕ} {t : S → ℕ}

/-- Transport the labels. A rotation leaves these unchanged. -/
def moveLabels (g : Motion h t) (a : I ⊕ S → L) : I ⊕ S → L :=
  fun u => a (g.labels.symm u)

@[simp] theorem moveLabels_apply (g : Motion h t) (a : I ⊕ S → L) (u : I ⊕ S) :
    moveLabels g a (g.labels u) = a u := by simp [moveLabels]

@[simp] theorem moveLabels_spin (r : Rotation h) (a : I ⊕ S → L) :
    moveLabels (Motion.spin t r) a = a := by
  funext u
  cases u <;> rfl

@[simp] theorem moveTable_high (f : Table h t) (i : I) (n : ℕ) :
    moveTable (Motion.high h t i n) f = shift (step h i n) f := by
  rw [← Motion.high_rot h t]
  rfl

private theorem change_one {a b : ℕ} (e : a = b) : change e 1 = 1 := by
  subst b
  rfl

/-- Successor is natural for every motion. -/
theorem next_move (g : Motion h t) (x : Point h) : next (g • x) = g • next x := by
  rcases x with ⟨i, k⟩
  change Sigma.mk (β := fun i => C (h i)) (g.permI i)
      ((change (g.levelI i).symm k + g.rot (g.permI i)) + 1) =
    Sigma.mk (β := fun i => C (h i)) (g.permI i)
      (change (g.levelI i).symm (k + 1) + g.rot (g.permI i))
  rw [map_add, change_one, add_right_comm]

/-- Both sides of the residue test move by the same amount. -/
theorem marked_move (g : Motion h t) (f : Table h t) (s : S) (x : Point h) :
    Marked (moveTable g f) (g.permS s) (g • x) ↔ Marked f s x := by
  rcases x with ⟨i, k⟩
  change reduce _ (t (g.permS s)) (change (g.levelI i).symm k + g.rot (g.permI i)) =
    moveTable g f (g.permI i) (g.permS s) ↔ reduce _ (t s) k = f i s
  rw [moveTable_apply, map_add, reduce_change (g.levelI i).symm (g.levelS s).symm,
    add_left_inj, EmbeddingLike.apply_eq_iff_eq]

theorem edge_move (g : Motion h t) (f : Table h t) (s : S) (x y : Point h) :
    Edge (moveTable g f) (g.permS s) (g • x) (g • y) ↔ Edge f s x y := by
  rw [Edge, Edge, marked_move, next_move, (MulAction.injective g).eq_iff]

/-- The label set indexed by the translated coordinates has the old value. -/
theorem Y_move (g : Motion h t) (a : I ⊕ S → L) (f : Table h t) (x : Point h) :
    Y (moveLabels g a) (moveTable g f) (g • x) = Y a f x := by
  ext u
  change (∃ s, t s = h (g.permI x.1) ∧ Marked (moveTable g f) s (g • x) ∧
      moveLabels g a (.inr s) = u) ↔ _
  rw [← g.permS.exists_congr_right, g.levelI]
  simp only [g.levelS, marked_move, ← Motion.labels_inr, moveLabels_apply]
  rfl

theorem code_move (g : Motion h t) (a : I ⊕ S → L) (f : Table h t) (x : Point h) :
    code (moveLabels g a) (moveTable g f) (g • x) = code a f x := by
  exact Prod.ext (moveLabels_apply g a (.inl x.1)) (Y_move g a f x)

/-- A point requires only its site and a rotation exception at that site. -/
theorem code_fixed (g : Motion h t) (a : I ⊕ S → L) (f : Table h t) {i : I}
    (hi : g.permI i = i) (hr : g.rot i = 0) (k : C (h i)) :
    code (moveLabels g a) (moveTable g f) ⟨i, k⟩ = code a f ⟨i, k⟩ := by
  simpa only [(g.smul_mk_fixed i k).mpr ⟨hi, hr⟩] using code_move g a f ⟨i, k⟩

theorem Xstar_move (g : Motion h t) (a : I ⊕ S → L) (f : Table h t) :
    Xstar (moveLabels g a) (moveTable g f) = Xstar a f := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨g⁻¹ • y, by simpa using (code_move g a f (g⁻¹ • y)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨g • x, code_move g a f x⟩

/-- The actual graph on coded pairs is supported by the single marker `s`.
The two subtype presentations are compared in their common ambient type. -/
theorem codeEdge_fixed (g : Motion h t) (a : I ⊕ S → L) (f : Table h t)
    {s : S} (hs : g.permS s = s) (p q : Xstar a f) :
    CodeEdge (moveLabels g a) (moveTable g f) s
        ⟨p.val, (Xstar_move g a f).symm ▸ p.property⟩
        ⟨q.val, (Xstar_move g a f).symm ▸ q.property⟩ ↔
      CodeEdge a f s p q := by
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    refine ⟨g⁻¹ • u, g⁻¹ • v, ?_, ?_, ?_⟩
    · apply (edge_move g f s _ _).mp
      simpa only [hs, smul_inv_smul] using he
    · rw [← code_move g a f, smul_inv_smul]
      exact hu
    · rw [← code_move g a f, smul_inv_smul]
      exact hv
  · rintro ⟨x, y, he, hx, hy⟩
    refine ⟨g • x, g • y, ?_, (code_move g a f x).trans hx, (code_move g a f y).trans hy⟩
    simpa only [hs] using (edge_move g f s _ _).mpr he

end
end Halving.Cycles
