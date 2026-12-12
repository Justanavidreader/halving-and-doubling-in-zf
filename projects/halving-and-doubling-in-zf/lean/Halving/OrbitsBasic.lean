/- Paper reference: Halving-and-doubling.latex, §7.
Diagonal rotation-orbit codes describe pairs of points. -/

import Halving.Matching
import Mathlib.GroupTheory.GroupAction.Basic

/-! Common codes for the diagonal rotation orbits on pairs. -/

namespace Halving

universe u v w

/-- A code in a common type for the orbit of an ordered pair under a single
rotation. A change of presentation may relabel the rotations and the points. -/
structure OrbitCode (K : Type u) (X : Type v) (C : Type w)
    [AddCommGroup K] [AddAction K X] where
  code : X → X → C
  exact_iff : ∀ x y x' y', code x y = code x' y' ↔
    ∃ k : K, k +ᵥ x = x' ∧ k +ᵥ y = y'

namespace OrbitCode

variable {K : Type u} {X : Type v} {C : Type w} [AddCommGroup K] [AddAction K X]

/-- The code of the point orbit, obtained from the diagonal pair. -/
def point (c : OrbitCode K X C) (x : X) : C := c.code x x

/-- The multiplicity set of the stabilizer of `x`, represented by point-orbit codes. -/
def fibre (c : OrbitCode K X C) (x : X) : Set C :=
  {i | ∃ y : X, c.point y = i ∧ AddAction.stabilizer K y = AddAction.stabilizer K x}

variable (c : OrbitCode K X C)

theorem point_eq_iff (x y : X) : c.point x = c.point y ↔ ∃ k : K, k +ᵥ x = y := by
  simp only [point, c.exact_iff, and_self]

@[simp] theorem point_vadd (k : K) (x : X) : c.point (k +ᵥ x) = c.point x :=
  ((c.point_eq_iff x _).2 ⟨k, rfl⟩).symm

@[simp] theorem code_vadd (k : K) (x y : X) : c.code (k +ᵥ x) (k +ᵥ y) = c.code x y :=
  ((c.exact_iff x y _ _).2 ⟨k, rfl, rfl⟩).symm

theorem stabilizer_eq {x y : X} (h : c.point x = c.point y) :
    AddAction.stabilizer K x = AddAction.stabilizer K y := by
  obtain ⟨k, rfl⟩ := (c.point_eq_iff x y).1 h
  ext g
  simp only [AddAction.mem_stabilizer_iff]
  rw [vadd_vadd, add_comm g k, add_vadd, vadd_left_cancel_iff]

theorem point_mem_fibre (x : X) : c.point x ∈ c.fibre x := ⟨x, rfl, rfl⟩

theorem fibre_eq {x y : X} (h : AddAction.stabilizer K x = AddAction.stabilizer K y) :
    c.fibre x = c.fibre y := by
  unfold fibre
  rw [h]

end OrbitCode

end Halving
