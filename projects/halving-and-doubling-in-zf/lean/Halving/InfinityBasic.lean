/- Paper reference: Halving-and-doubling.latex, §8.
The Kuratowski infinitude formula also handles Dedekind-finite sets. -/

import OAI.SetTheory.PartitionConsistency.Forcing.SymmetricChoice

/-!
# Infinitude in the pure language of set theory

The Kuratowski test uses a family containing the empty set and closed under
adjoining elements of `X`. For a finite `X`, induction puts `X` in every such
family. For an infinite `X`, the finite subsets of `X` give a family omitting
`X`. This tests ordinary infinitude in ZF, including Dedekind-finite sets.
-/

open OAI.PartitionConsistency

namespace Halving

/-- With free variable `X`, there is a family `U` containing ∅, closed under
`Y ↦ Y ∪ {x}` for every `x ∈ X`, and omitting `X`.
The indices of `X, U, Y, x, Z, z` in the closure clause are `0, 1, 2, 3, 4, 5`. -/
def infiniteSet : Formula 1 :=
  .ex <| .conj
    (.ex (.conj (.mem 2 1) (SetLanguage.empty 2)))
    (.conj
      (.all (.all (.imp (.conj (.mem 2 1) (.mem 3 0))
        (.ex (.conj (.mem 4 1)
          (.all (.iff (.mem 5 4) (.disj (.mem 5 2) (.equal 5 3)))))))))
      (.neg (.mem 0 1)))

/-- The semantic content of the formula in an arbitrary relational structure. -/
theorem realize_infiniteSet {M : Type*} (E : M → M → Prop) (X : M) :
    Formula.Realize E ![X] infiniteSet ↔
      ∃ U, (∃ Y, E Y U ∧ ∀ z, ¬ E z Y) ∧
        (∀ Y x, E Y U ∧ E x X → ∃ Z, E Z U ∧ ∀ z, E z Z ↔ E z Y ∨ z = x) ∧
        ¬ E X U := by
  simp only [infiniteSet, SetLanguage.empty, Formula.Realize, Formula.realize_rename,
    Formula.neg, Formula.iff, ← iff_iff_implies_and_implies]
  rfl

/-- In the concrete set universe, the formula agrees with the usual set predicate. -/
theorem realize_infiniteSet_zf (X : ZFSet) :
    Formula.Realize (fun a b : ZFSet => a ∈ b) ![X] infiniteSet ↔
      Set.Infinite (X : Set ZFSet) := by
  rw [realize_infiniteSet]
  constructor
  · rintro ⟨U, ⟨Y, hY, hnone⟩, hstep, homit⟩ hfin
    have build (s : Set ZFSet) (hs : s.Finite) (hsub : s ⊆ (X : Set ZFSet)) :
        ∃ Z : ZFSet, Z ∈ U ∧ (Z : Set ZFSet) = s := by
      induction s, hs using Set.Finite.induction_on with
      | empty => exact ⟨Y, hY, Set.eq_empty_of_forall_notMem hnone⟩
      | @insert a s _ _ ih =>
        obtain ⟨W, hW, hw⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hsub)
        obtain ⟨Z, hZ, hz⟩ := hstep W a ⟨hW, hsub (Set.mem_insert _ _)⟩
        refine ⟨Z, hZ, ?_⟩
        rw [← hw]
        exact Set.ext fun z => (hz z).trans or_comm
    obtain ⟨Z, hZ, heq⟩ := build X hfin Set.Subset.rfl
    have hZX : Z = X := ZFSet.ext fun z => Set.ext_iff.mp heq z
    exact homit (hZX ▸ hZ)
  · intro hi
    let U := ZFSet.sep (fun Y : ZFSet => Set.Finite (Y : Set ZFSet)) X.powerset
    refine ⟨U, ⟨∅, ?_, fun z => ZFSet.notMem_empty z⟩, ?_, ?_⟩
    · exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (by simp), by simp⟩
    · rintro Y x ⟨hY, hx⟩
      obtain ⟨hsub, hfin⟩ := ZFSet.mem_sep.mp hY
      refine ⟨insert x Y, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ?_, ?_⟩,
        fun z => ZFSet.mem_insert_iff.trans or_comm⟩
      · intro z hz
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
        · exact hx
        · exact ZFSet.mem_powerset.mp hsub hz
      · rw [ZFSet.coe_insert]
        exact hfin.insert x
    · exact fun h => hi (ZFSet.mem_sep.mp h).2

end Halving
