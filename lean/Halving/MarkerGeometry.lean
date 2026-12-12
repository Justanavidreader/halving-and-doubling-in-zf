/- Paper reference: Halving-and-doubling.latex, §4.
This auxiliary interface isolates the diagram properties needed for the cycle obstruction. -/

import Halving.Support

/-! Minimal diagram properties used for the finite-cycle obstruction. -/

namespace Halving.Forcing

open Halving.Support
open scoped Cardinal

universe u
variable {I J D : Type u} {h : I → ℕ} {t : J → ℕ} [PartialOrder D]

/-- Only the marker side needs to move. Its copies must be compatible
when their intersection is exactly the common starting diagram. -/
structure MarkerGeometry (d : Motion h t →* (D ≃o D)) where
  labels : D → Set J
  small : ∀ r, #(labels r) ≤ ℵ₁
  bounded : ∀ r, ∃ n, ∀ j ∈ labels r, t j ≤ n
  cover : ∀ (A : Set J), #A ≤ ℵ₁ → (∃ n, ∀ j ∈ A, t j ≤ n) →
    ∀ p : D, ∃ q ≤ p, A ⊆ labels q
  amalgamate : ∀ r q : D, r ≤ q → ∀ g : Motion h t, g.permI = 1 →
    (∀ s ∈ labels q, g.permS s = s) →
    (∀ s ∈ labels r, g.permS s ∈ labels r → s ∈ labels q) →
    ∃ w, w ≤ r ∧ w ≤ d g r

end Halving.Forcing
