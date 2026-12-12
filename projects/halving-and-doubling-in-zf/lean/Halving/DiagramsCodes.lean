/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Finite-merger and copying requests are encoded using earlier arrow positions. -/

import Mathlib.Data.Nat.Basic

/-!
# Coding requests by previous arrow positions

A slot has a stage stamp and a local index. `none` denotes the initial
category. For a copying command the n-field codes the loop sequence. In a
merging command the first k entries of q specify the source levels, and the
table of marks describes all requested overlaps.
-/

namespace Halving.Diagrams

abbrev Slot (I : Type) := Option I × (ℕ → ℕ)

structure Command (I : Type) where
  insert : Bool
  h : ℕ
  k : ℕ
  a : Slot I
  e : Slot I
  n : ℕ → Slot I
  q : ℕ → ℕ
  marks : ℕ → ℕ → Option (ℕ × Slot I × Slot I)

end Halving.Diagrams
