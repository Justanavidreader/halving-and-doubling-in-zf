/- Paper reference: Halving-and-doubling.latex, §4.
Point names and a rotation test express the obstruction without an internal enumeration. -/

import Halving.Language
import Halving.CyclesBasic

/-! A presentation of the witness by names of points. -/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles

namespace Halving.Forcing

universe u v w t
variable {P : Type w} [PartialOrder P] {Γ : Type v} [Group Γ]

/-- The points are dense among names of elements. They are not assumed to
be a sequence with a common support or an enumeration in the model. -/
structure CycleNames (S : SymmetricSystem.{u} P Γ) {I : Type t} (h : I → ℕ) where
  carrier : S.Name
  point : Point h → S.Name
  mem : ∀ p x, S.atomic.MemF p (point x) carrier
  distinct : ∀ p x y, S.atomic.EqF p (point x) (point y) → x = y
  exhaustive : ∀ p y, S.atomic.MemF p y carrier → ∃ q, q ≤ p ∧ ∃ x, S.atomic.EqF q y (point x)

namespace CycleNames
variable {S : SymmetricSystem.{u} P Γ} {I : Type t} {h : I → ℕ} (N : CycleNames S h)

/-- Local restriction and motion test of §4. The replacement condition s
need not extend r. Only the edge and the common base q must be retained. -/
def RotationTest (p : P) : Prop :=
  ∀ (f : Bool → S.Name) (a : P), a ≤ p →
  ∃ q, q ≤ a ∧ ∃ (i : I) (n : ℕ), n < h i ∧
    ∀ (b : Bool) (k : C (h i)) (y : Point h), y.1 ≠ i →
    ∀ r, r ≤ q → S.App r (f b) (N.point ⟨i,k⟩) (N.point y) →
    ∃ (s : P) (g : Γ), s ≤ q ∧ S.App s (f b) (N.point ⟨i,k⟩) (N.point y) ∧
      g • f b = f b ∧ (∀ x, g • N.point x = N.point (rotate (step h i n) x)) ∧
      ∃ t, t ≤ s ∧ t ≤ S.move g s

end CycleNames
end Halving.Forcing
