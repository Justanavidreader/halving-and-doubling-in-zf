/- Paper reference: Halving-and-doubling.latex, §6.
A rotation invisible at level m has a 2^m-th root on the same finite support. -/

import Halving.SupportMotion

/-!
# The marker kernel for finitely supported rotations

A rotation invisible at a level-`m` marker has a `2^m`-th root on the
same set of sites. Division is performed on the least representatives.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

universe u

variable {I : Type u} {h : I → ℕ}

/-- A finite rotation uses only sites in `W`. -/
def On (W : Set I) (g : Rotation h) : Prop := ∀ i ∉ W, g i = 0

/-- Divide the least nonnegative representatives by `2^m`. -/
def divide (m : ℕ) (g : Rotation h) : Rotation h :=
  DFinsupp.mapRange (fun i x => ((x.val / 2 ^ m : ℕ) : C (h i)))
    (fun _ => by simp) g

@[simp] theorem divide_apply (m : ℕ) (g : Rotation h) (i : I) :
    divide m g i = ((g i).val / 2 ^ m : ℕ) := rfl

theorem On.divide {W : Set I} {g : Rotation h} (hg : On W g) (m : ℕ) :
    On W (Codes.divide m g) := by
  intro i hi
  simp [hg i hi]

theorem mul_div_eq_of_reduce_zero {a m : ℕ} {x : C a} (hx : reduce a m x = 0) :
    (2 ^ m : ℕ) • ((x.val / 2 ^ m : ℕ) : C a) = x := by
  rcases le_total a m with ham | hma
  · have hz : x = 0 := reduce_injective ham (hx.trans (map_zero _).symm)
    simp [hz]
  · have hd : 2 ^ m ∣ x.val := by
      have hv : (x.val : C (min a m)) = 0 := by
        rw [← map_natCast (reduce a m), ZMod.natCast_zmod_val]
        exact hx
      rw [min_eq_right hma, ZMod.natCast_eq_zero_iff] at hv
      exact hv
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

theorem reduce_mul (a m : ℕ) (x : C a) :
    reduce a m ((2 ^ m : ℕ) • x) = 0 := by
  rw [nsmul_eq_mul, map_mul, reduce_step le_rfl, zero_mul]

/-- Exact kernel on each cycle, including heights below the marker. -/
theorem reduce_eq_zero_iff {a m : ℕ} (x : C a) :
    reduce a m x = 0 ↔ ∃ y : C a, (2 ^ m : ℕ) • y = x := by
  constructor
  · intro hx
    exact ⟨_, mul_div_eq_of_reduce_zero hx⟩
  · rintro ⟨y, rfl⟩
    exact reduce_mul _ _ _

/-- Exact kernel with the support condition retained. -/
theorem kernel_iff {m : ℕ} {W : Set I} {g : Rotation h} (hg : On W g) :
    (∀ i ∈ W, reduce (h i) m (g i) = 0) ↔
      ∃ y : Rotation h, On W y ∧ (2 ^ m : ℕ) • y = g := by
  constructor
  · intro zero
    refine ⟨divide m g, hg.divide m, DFinsupp.ext ?_⟩
    intro i
    rw [DFinsupp.nsmul_apply, divide_apply]
    apply mul_div_eq_of_reduce_zero
    by_cases hi : i ∈ W
    · exact zero i hi
    · rw [hg i hi, map_zero]
  · rintro ⟨y, _, rfl⟩ i _
    rw [DFinsupp.nsmul_apply, reduce_mul]

end Halving.Codes
