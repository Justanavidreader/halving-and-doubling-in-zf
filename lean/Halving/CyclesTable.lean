/- Paper reference: Halving-and-doubling.latex, §3.
Symmetries relabel incidence coordinates and add reduced rotations. -/

import Halving.SupportMotion

/-!
# Transport of incidence tables

A motion acts on both indices of the incidence table and then adds the
appropriate reduction of its rotation at the new site.
-/

namespace Halving.Cycles

open Halving.Support
noncomputable section
universe u v

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}

/-- The incidence table in the presentation transported by `g`. -/
def moveTable (g : Motion h t) (f : Table h t) : Table h t :=
  fun i s => change (congrArg₂ min (g.levelI_symm i) (g.levelS_symm s))
    (f (g.permI.symm i) (g.permS.symm s)) + reduce _ _ (g.rot i)

theorem moveTable_apply (g : Motion h t) (f : Table h t) (i : I) (s : S) :
    moveTable g f (g.permI i) (g.permS s) =
      change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) (f i s) +
        reduce _ _ (g.rot (g.permI i)) := by
  unfold moveTable
  congr 1
  suffices ∀ (j : I) (r : S)
      (e : min (h j) (t r) = min (h (g.permI i)) (t (g.permS s))),
      j = i → r = s → change e (f j r) =
        change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) (f i s) from
    this _ _ _ (g.permI.symm_apply_apply i) (g.permS.symm_apply_apply s)
  rintro j r e rfl rfl
  rfl

@[simp] theorem moveTable_one (f : Table h t) : moveTable 1 f = f := by
  funext i s
  change f i s + reduce _ _ 0 = _
  rw [map_zero, add_zero]

theorem moveTable_mul (g k : Motion h t) (f : Table h t) :
    moveTable (g * k) f = moveTable g (moveTable k f) := by
  funext j r
  obtain ⟨i, rfl⟩ := (g * k).permI.surjective j
  obtain ⟨s, rfl⟩ := (g * k).permS.surjective r
  rw [moveTable_apply]
  simp only [Motion.mul_permI, Motion.mul_permS, Equiv.Perm.mul_apply, moveTable_apply,
    Motion.mul_rot_at, map_add, change_trans]
  erw [map_add (reduce _ _), reduce_change (g.levelI (k.permI i)).symm (g.levelS (k.permS s)).symm, add_comm
    (reduce _ _ (g.rot _)), add_assoc]
  rfl

@[simp] theorem moveTable_spin (g : Rotation h) (f : Table h t) :
    moveTable (Motion.spin t g) f = shift g f := rfl

end
end Halving.Cycles
