/- Paper reference: Halving-and-doubling.latex, §6.
Unpinned rotations supply the local action used in the common-fibre construction. -/

import Halving.LocalityRotations
import Halving.CodesFibre

/-!
# Rotation hypotheses for the common-fibre construction

The unpinned rotations vanish on the countable set used by the support
of the input. The local name and equality hypotheses of the code
construction follow from the checked first-coordinate trace lemmas.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Codes

namespace Halving.Locality

noncomputable section
universe u v

namespace Geometry

variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ} {L : Set I}
  [PartialOrder D] {P : Type v} [Group P] {d : Motion h t →* (D ≃o D)}
  (G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S))
  {F : GenericFilter (SumData h t B)} {α : Ordinal.{u}}
  {base : D} {X : (system (Motion.sumProductAction B d)).Name}
  (hX : G.Local base X) (hc : G.InCone base)
  (R : Layout h t L P (Set.Iic base))

theorem localFacts (hG : G.Equivariant) (he : G.endpts = Support.endpts I S B)
    (hf : ∀ s : Set.Iic base, G.root s.val = Fix h t (R.labels s))
    (hs : ∀ (a : Rotation h) (s : D), d (Motion.spin t a) s = s)
    (hm : ∀ (s : Set.Iic base) j, Sum.inr j ∈ G.labels s.val → t j ≤ t (R.root s).2)
    (hfix : ∀ a : Rotation h, On Lᶜ a → Motion.spin t a • X = X) (m : ℕ) :
    LocalFacts R (Motion.sumProductAction B d) m (G.localNames F α hX hc) :=
  ⟨G.fixed_at hX hc R hf, G.invisible hX hc R hG he hs hm hfix m⟩

theorem spin_fixed_of_support {J : Set (I ⊕ S)} (ha : Support.Admissible h t J L)
    (hx : ∀ g ∈ fixOn h t J L, g • X = X) (a : Rotation h) (h : On Lᶜ a) :
    Motion.spin t a • X = X := by
  apply hx
  apply (mem_fixOn ha.subset).mpr
  exact ⟨by simp,fun i hi => h i (fun hn => hn hi)⟩

end Geometry

end

end Halving.Locality
