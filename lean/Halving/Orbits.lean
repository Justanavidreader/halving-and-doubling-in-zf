/- Paper reference: Halving-and-doubling.latex, §7.
Copying, multiplicity and diagonal codes together yield an invariant oriented edge rule. -/

import Halving.OrbitsEdge
import Halving.OrbitsGroup
import Mathlib.Data.Fintype.BigOperators

/-!
Sections 6 and 7 of *Halving and doubling infinite cardinals in ZF*.

* A failed marker replacement gives infinitely many orbits of the same type.
* A fixed point also has infinitely many copies.
* For finite multiplicities the remaining points belong to the old part,
  where the rotation action extends from the doubles to a bounded-exponent group.

The result is a single oriented edge rule, invariant under rotation and natural
under simultaneous relabelling of points, names and rotations preserving the
diagonal codes. No finite support restriction on the carrier is required here.
-/

namespace Halving.OrbitCode

open AddAction

universe u v w u' v'

private theorem even_of_slices {A : Type u} {B : Type v} [Finite A] (f : A → B)
    (h : ∀ a : A, Even (Nat.card {b : A // f b = f a})) : Even (Nat.card A) := by
  classical
  let g := Set.rangeFactorization f
  let _ := Fintype.ofFinite (Set.range f)
  have hf (b : Set.range f) : Even (Nat.card {a : A // g a = b}) := by
    obtain ⟨a, rfl⟩ := (show Function.Surjective g from Set.rangeFactorization_surjective) b
    let e : {x : A // g x = g a} ≃ {x : A // f x = f a} :=
      (Equiv.refl A).subtypeEquiv (fun _ => Subtype.ext_iff)
    rw [Nat.card_congr e]
    exact h a
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  choose n hn using hf
  exact ⟨∑ b, n b, by simp only [hn, Finset.sum_add_distrib]⟩

variable {K : Type u} {X : Type v} {C : Type w} [AddCommGroup K] [AddAction K X]
    {H : Type u'} {Y : Type v'} [AddCommGroup H] [AddAction H Y]
    (c : OrbitCode K X C) (ι : Y ↪ X) (φ : K →+ H)
    (range_eq : φ.range = doubles H) (compat : ∀ (k : K) (y : Y), ι (φ k +ᵥ y) = k +ᵥ ι y)

include compat in
/-- The old rotations preserve the stabilizer under the new rotations. -/
theorem stabilizer_translate (a : H) (y : Y) :
    stabilizer K (ι (a +ᵥ y)) = stabilizer K (ι y) := by
  ext k
  simp only [mem_stabilizer_iff, ← compat, ι.injective.eq_iff]
  rw [vadd_vadd, add_comm (φ k), add_vadd, vadd_left_cancel_iff]

include range_eq compat in
/-- Any finite multiplicity class consisting of moving points represented
on the old part has even cardinality. The old part is embedded by `ι`; the
image of the new group under `φ` is exactly the subgroup of doubles. -/
theorem even_fibre (x : X) (hf : (c.fibre x).Finite) (hm : stabilizer K x ≠ ⊤)
    (cover : ∀ z : X, stabilizer K z = stabilizer K x → z ∈ Set.range ι)
    (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0) :
    Even (Nat.card (c.fibre x)) := by
  classical
  let _ := hf.to_subtype
  have lift (i : c.fibre x) :
      ∃ y : Y, c.point (ι y) = i.val ∧ stabilizer K (ι y) = stabilizer K x := by
    obtain ⟨z, hz, hs⟩ := i.property
    obtain ⟨y, rfl⟩ := cover z hs
    exact ⟨y, hz, hs⟩
  choose rep hrep hstab using lift
  -- Partition the finite set of new orbit codes by their containing old orbit.
  let old := fun i : c.fibre x => orbit H (rep i)
  apply even_of_slices old
  intro i
  have fibres (j : c.fibre x) :
      old j = old i ↔ j.val ∈ c.splitCodes (H := H) ι (rep i) := by
    unfold old
    rw [orbit_eq_iff, mem_orbit_iff]
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, by simp only [h, hrep]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨k, hk⟩ := (c.point_eq_iff _ _).mp (ha.trans (hrep j).symm)
      rw [← compat, ι.injective.eq_iff, vadd_vadd] at hk
      exact ⟨_, hk⟩
  have inside : c.splitCodes (H := H) ι (rep i) ⊆ c.fibre x := by
    rintro z ⟨a, rfl⟩
    exact ⟨_, rfl, (stabilizer_translate ι φ compat a (rep i)).trans (hstab i)⟩
  let slice : {j : c.fibre x // old j = old i} ≃ c.splitCodes (H := H) ι (rep i) :=
    { toFun := fun j => ⟨j.val.val, (fibres j.val).mp j.property⟩
      invFun := fun j => ⟨⟨j.val, inside j.property⟩, (fibres _).mpr j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr slice]
  apply c.split_even ι φ range_eq compat (rep i) _ n hkill
  intro hy
  apply hm
  rw [← hstab i]
  apply top_unique
  intro k _
  have hk : φ k ∈ stabilizer H (rep i) := by rw [hy]; trivial
  rw [mem_stabilizer_iff, ← compat, mem_stabilizer_iff.mp hk]

include range_eq compat in
/-- The two infinitude conclusions of the copying argument, together with
the action on the old part, imply the multiplicity criterion. -/
theorem evenMultiplicity_of_copies
    (marker : ∀ x : X, x ∉ Set.range ι → (c.fibre x).Infinite)
    (fixed : ∀ x : X, stabilizer K x = ⊤ → (c.fibre x).Infinite)
    (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0) :
    c.EvenMultiplicity := by
  intro x
  rcases (c.fibre x).finite_or_infinite with hf | hi
  · have hm : stabilizer K x ≠ ⊤ := fun h => fixed x h hf
    refine c.even_fibre ι φ range_eq compat x hf hm ?_ n hkill
    intro z hz
    by_contra he
    exact marker z he (by rw [c.fibre_eq hz]; exact hf)
  · let _ := hi.to_subtype
    simp [Nat.card_eq_zero_of_infinite]

/-- Principal ideal. All rotations fix the points, and the largest fibre is infinite. -/
theorem evenMultiplicity_of_fixed [Infinite X] (h : ∀ (k : K) (x : X), k +ᵥ x = x) :
    c.EvenMultiplicity := by
  intro x
  let f : X → c.fibre x := fun y =>
    ⟨c.point y, y, rfl, SetLike.ext (fun k => by simp only [mem_stabilizer_iff, h])⟩
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨k, hk⟩ := (c.point_eq_iff a b).mp (congrArg Subtype.val hab)
    exact (h k a).symm.trans hk
  let _ := Infinite.of_injective f hf
  simp [Nat.card_eq_zero_of_infinite]

include range_eq compat in
/-- Combining parity and the common ordinal table gives an equivariant matching.
The additional covariance statement is `edge_transport`. -/
theorem matching_of_copies
    (marker : ∀ x : X, x ∉ Set.range ι → (c.fibre x).Infinite)
    (fixed : ∀ x : X, stabilizer K x = ⊤ → (c.fibre x).Infinite)
    (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0)
    {r : C → C → Prop} [IsWellOrder C r] (book : OrdinalPairings (Ordinal.type r)) :
    IsOrientedMatching (c.edge book) ∧
      ∀ (k : K) (x y : X), c.edge book (k +ᵥ x) (k +ᵥ y) ↔ c.edge book x y :=
  ⟨c.edge_matching book (c.evenMultiplicity_of_copies ι φ range_eq compat marker fixed n hkill),
    c.edge_vadd book⟩

end Halving.OrbitCode
