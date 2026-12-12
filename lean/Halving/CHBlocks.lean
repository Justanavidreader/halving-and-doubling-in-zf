/- Paper reference: Halving-and-doubling.latex, §8. The ω₁ × ω blocks
   provide distinct bit coordinates for the internal CH enumeration. -/

import Halving.CHLanguage
import Halving.CyclesExample

open Cardinal
open scoped Cardinal

namespace Halving.CH
noncomputable section

abbrev Index := ↥(Halving.omegaOne)
abbrev Digit := ↥(ZFSet.omega : ZFSet.{0})

theorem index_card : #Index = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
  rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Ordinal.card_omega]

theorem index_large : Uncountable Index := by
  constructor
  intro h
  have hh := Cardinal.mk_le_aleph0_iff.mpr h
  rw [index_card] at hh
  have hlt : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
    simp
  exact hlt.not_ge hh

private def digitFn (n : ℕ) : Digit := ⟨ZFSet.mk (PSet.ofNat n), by
  change ZFSet.mk (PSet.ofNat n) ∈ ZFSet.mk PSet.omega
  rw [ZFSet.mk_mem_iff]
  exact ⟨ULift.up n, PSet.Equiv.rfl⟩⟩

theorem digit_small : Countable Digit := by
  let : Nonempty Digit := ⟨digitFn 0⟩
  apply countable_iff_exists_surjective.mpr
  refine ⟨digitFn, ?_⟩
  rintro ⟨x, hx⟩
  rw [← ZFSet.mk_out x] at hx
  change ZFSet.mk x.out ∈ ZFSet.mk PSet.omega at hx
  rw [ZFSet.mk_mem_iff] at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n.down, Subtype.ext ?_⟩
  exact (Quotient.sound hn.symm).trans (ZFSet.mk_out x)

/-- Allocate one bit coordinate to each index and digit in §8. -/
def block : (Index × Digit) ↪ Halving.Cycles.Example.Bit := by
  have hd : #Digit ≤ (ℵ₀ : Cardinal.{1}) := Cardinal.mk_le_aleph0_iff.mpr digit_small
  have hbound : #(Index × Digit) ≤ Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
    calc
      #(Index × Digit) = #Index * #Digit := by simp [Cardinal.mk_prod]
      _ ≤ Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) * ℵ₀ := by
        gcongr
        exact index_card.le
      _ = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
        apply Cardinal.mul_eq_left
        · simp
        · simp
        · exact Cardinal.aleph0_ne_zero
  apply Classical.choice
  apply Cardinal.lift_mk_le'.mp
  simpa [Halving.Cycles.Example.Bit, Cardinal.mk_out] using hbound
end

end Halving.CH
