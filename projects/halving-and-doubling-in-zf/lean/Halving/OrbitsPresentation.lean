/- Paper reference: Halving-and-doubling.latex, §7.
Fixed ground choices act simultaneously on all canonical ideal fibres. -/

import Halving.Codes
import Halving.OrbitsCopying
import Halving.IdealsTransport

/-!
# Simultaneous choice on the canonical fibres

The well-orders and ordinal pairings are fixed before considering an ideal.
For a proper ideal the input consists of the two copying stages and the old
marker action on the part represented using the original markers. For the
largest ideal one only needs the bound on levels and infinitude at the root.
-/

namespace Halving

open Support

universe u v x y p d

/-- The common well-orders of ground codes and prechosen pairings of ordinals. -/
structure GroundOrders (h : I → ℕ) (N : Type v) where
  lt : ∀ m, Codes.Code h m N → Codes.Code h m N → Prop
  [well : ∀ m, IsWellOrder _ (lt m)]
  book : ∀ m, OrdinalPairings (Ordinal.type (lt m))

variable {I : Type u} {h : I → ℕ} {N : Type v}

theorem GroundOrders.exists_orders (h : I → ℕ) (N : Type v) : Nonempty (GroundOrders h N) :=
  ⟨{ lt := fun _ => WellOrderingRel
     well := fun _ => WellOrderingRel.isWellOrder
     book := fun _ => Classical.choice (OrdinalPairings.exists_table _) }⟩

/-- The presentation at one inhabited ideal. The reference marker level
`m` and available index sets `W` are shared by all placements. `J` is the
current set of unpinned indices surviving throughout the ideal. -/
structure FibrePresentation (h : I → ℕ) (N : Type v) [AddAction (Rotation h) N]
    (m : ℕ) (W : ℕ → Set I) (X : Type x) where
  J : Set I
  [act : AddAction (rotationGroup h J m) X]
  P : Type p
  D : Type d
  presentation : Codes.Presentation h m N W P D (rotationGroup h J m) X

namespace FibrePresentation

attribute [local instance] act GroundOrders.well

variable [AddAction (Rotation h) N] {m : ℕ} {W : ℕ → Set I} {X : Type x} {Y : Type y}
    (t : FibrePresentation h N m W X) (ord : GroundOrders h N)

/-- One relation on each canonical fibre, using its actual diagonal codes. -/
def edge : X → X → Prop := (t.presentation.orbitCode (ord.lt m)).edge (ord.book m)

/-- An identification preserving the placement and rotation data on individual
names suffices. There is no hypothesis about matching choices or code equality. -/
inductive Corresponds (e : X ≃ Y) :
    ∀ {n : ℕ} {V : ℕ → Set I}, FibrePresentation h N n V Y → Prop where
  | mk (s : FibrePresentation h N m W Y)
      (φ : rotationGroup h t.J m ≃+ rotationGroup h s.J m)
      (move : ∀ k x, e (k +ᵥ x) = φ k +ᵥ e x)
      (transport : t.presentation.Transport s.presentation e) :
      Corresponds e s

/-- Covariance under a change of presentation, before any multiplicity argument. -/
theorem edge_iff {n : ℕ} {V : ℕ → Set I} {s : FibrePresentation h N n V Y}
    {e : X ≃ Y} (H : t.Corresponds e s) (x y : X) :
    t.edge ord x y ↔ s.edge ord (e x) (e y) := by
  cases H with
  | mk s φ he tr => exact (tr.edge_iff φ he (ord.lt m) (ord.book m) x y).symm

/-- The largest ideal. All its indices are at or below the marker level. -/
theorem matching_at_root [Infinite X] (low : ∀ i ∈ t.J, h i ≤ m) :
    IsOrientedMatching (t.edge ord) := by
  apply OrbitCode.edge_matching
  apply OrbitCode.evenMultiplicity_of_fixed
  intro g x
  rw [rotationGroup_trivial low g, zero_vadd]

/-- Any proper ideal. The argument invokes the actual copying, splitting,
and diagonal orbit selection theorems. -/
theorem matching_at_proper (d : ReplacementData h t.J m X) :
    IsOrientedMatching (t.edge ord) :=
  (t.presentation.orbitCode (ord.lt m)).edge_matching (ord.book m) (d.even _)

include ord in
theorem infinite_at_proper (d : ReplacementData h t.J m X) (x : X) :
    Infinite X :=
  d.infinite_of_point (t.presentation.orbitCode (ord.lt m)) x

end FibrePresentation
end Halving
