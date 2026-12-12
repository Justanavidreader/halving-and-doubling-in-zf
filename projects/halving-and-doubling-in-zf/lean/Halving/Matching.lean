/- Paper reference: Halving-and-doubling.latex, §1.
The relation records a choice of direction for every pair of the partition. -/

import Mathlib.Logic.Equiv.Defs

/-! Oriented matchings as graphs. The direction of an edge specifies its first endpoint. -/

namespace Halving

universe u v

/-- Each point has exactly one mate and each matched pair has exactly one direction. -/
structure IsOrientedMatching {X : Type u} (R : X → X → Prop) : Prop where
  asymm : ∀ ⦃x y⦄, R x y → ¬ R y x
  unique : ∀ x, ∃! y, R x y ∨ R y x

namespace IsOrientedMatching

/-- Pull a matching back along an identification of the point sets. -/
theorem pullback {A : Type u} {B : Type v} {R : B → B → Prop}
    (h : IsOrientedMatching R) (e : A ≃ B) :
    IsOrientedMatching (fun x y => R (e x) (e y)) := by
  refine ⟨fun _ _ hxy => h.asymm hxy, ?_⟩
  intro x
  obtain ⟨y, hy, unique⟩ := h.unique (e x)
  refine ⟨e.symm y, by simpa using hy, ?_⟩
  intro z hz
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact unique (e z) hz

end IsOrientedMatching

end Halving
