/- Paper reference: Halving-and-doubling.latex, §6.
Actual rotation groups change with the marker level. -/

import Halving.Orbits
import Halving.SupportExceptional
import Halving.CodesReduction

/-! The actual rotation groups and the change of marker level in Section 6. -/

namespace Halving.Support

open Halving.Cycles Halving.Codes

universe u
variable {I : Type u} {h : I → ℕ} {J : Set I} {m : ℕ} {g : Rotation h}

/-- The subgroup `2^m A_J` of all rotations supported on `J` invisible to level `m`. -/
def rotationGroup (h : I → ℕ) (J : Set I) (m : ℕ) : AddSubgroup (Rotation h) where
  carrier := {g | ∃ y : Rotation h, On J y ∧ (2 ^ m : ℕ) • y = g}
  zero_mem' := ⟨0, fun _ _ => rfl, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, fun i hi => by simp [hy i hi, hz i hi], by rw [nsmul_add]⟩
  neg_mem' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, fun i hi => by simp [hy i hi], smul_neg _ _⟩

theorem on_of_mem_rotationGroup (hg : g ∈ rotationGroup h J m) : On J g := by
  obtain ⟨y, hy, rfl⟩ := hg
  intro i hi
  rw [DFinsupp.nsmul_apply, hy i hi, smul_zero]

theorem mem_rotationGroup_iff :
    g ∈ rotationGroup h J m ↔ On J g ∧ ∀ i ∈ J, reduce (h i) m (g i) = 0 :=
  ⟨fun hg => ⟨on_of_mem_rotationGroup hg, (kernel_iff (on_of_mem_rotationGroup hg)).mpr hg⟩,
    fun hg => (kernel_iff hg.1).mp hg.2⟩

theorem restrict_pow_mem (J : Set I) (m : ℕ) (y : Rotation h) :
    restrict J ((2 ^ m : ℕ) • y) ∈ rotationGroup h J m := by
  rw [mem_rotationGroup_iff]
  refine ⟨fun i hi => restrict_notMem _ hi, ?_⟩
  intro i hi
  rw [restrict_mem _ hi, DFinsupp.nsmul_apply, reduce_mul]

theorem restrict_mem_rotationGroup {J' : Set I} (hg : g ∈ rotationGroup h J m) :
    restrict J' g ∈ rotationGroup h J' m := by
  obtain ⟨y, _, rfl⟩ := hg
  exact restrict_pow_mem _ _ _

theorem rotationGroup_killed {b : ℕ} (hb : ∀ i ∈ J, h i ≤ b) (a : rotationGroup h J m) :
    (2 ^ b : ℕ) • a = 0 := by
  apply Subtype.ext
  change (2 ^ b : ℕ) • a.val = (0 : Rotation h)
  ext i
  rw [DFinsupp.nsmul_apply]
  by_cases hi : i ∈ J
  · have hz : ((2 ^ b : ℕ) : C (h i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ (hb i hi))
    rw [nsmul_eq_mul, hz, zero_mul]
    rfl
  · rw [on_of_mem_rotationGroup a.property i hi, smul_zero]
    rfl

theorem rotationGroup_trivial (hb : ∀ i ∈ J, h i ≤ m) (a : rotationGroup h J m) :
    a = 0 := by
  apply Subtype.ext
  obtain ⟨ha, hr⟩ := mem_rotationGroup_iff.mp a.property
  ext i
  by_cases hi : i ∈ J
  · exact reduce_injective (hb i hi) ((hr i hi).trans (map_zero _).symm)
  · exact ha i hi

theorem rotationGroup_succ_le (h : I → ℕ) (J : Set I) (m : ℕ) :
    rotationGroup h J (m + 1) ≤ rotationGroup h J m := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(2 : ℕ) • y, fun i hi => ?_, ?_⟩
  · rw [DFinsupp.nsmul_apply, hy i hi, smul_zero]
  · rw [pow_succ', mul_nsmul]

/-- Restriction of the old action along this inclusion is the new action. -/
def rotationStep (h : I → ℕ) (J : Set I) (m : ℕ) :
    rotationGroup h J (m + 1) →+ rotationGroup h J m :=
  AddSubgroup.inclusion (rotationGroup_succ_le h J m)

theorem rotationStep_range (h : I → ℕ) (J : Set I) (m : ℕ) :
    (rotationStep h J m).range = doubles (rotationGroup h J m) := by
  ext x
  rw [AddMonoidHom.mem_range, mem_doubles]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy, he⟩ := a.property
    refine ⟨⟨(2 ^ m : ℕ) • y, y, hy, rfl⟩, ?_⟩
    apply Subtype.ext
    change (2 : ℕ) • (2 ^ m : ℕ) • y = a.val
    rw [← mul_nsmul, ← pow_succ, he]
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy, he⟩ := a.property
    refine ⟨⟨(2 : ℕ) • a.val, y, hy, ?_⟩, rfl⟩
    rw [pow_succ, mul_nsmul, he]

/-- Relabelling direct-sum coordinates as an additive homomorphism. -/
noncomputable def reindexHom (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) :
    Rotation h →+ Rotation h where
  toFun := Motion.reindex π hp
  map_zero' := Motion.reindex_zero _ _
  map_add' := Motion.reindex_add _ _

theorem reindex_mem_rotationGroup {J' : Set I} (π : Equiv.Perm I)
    (hp : ∀ i, h (π i) = h i) (hπ : ∀ i, π i ∈ J' ↔ i ∈ J)
    (hg : g ∈ rotationGroup h J m) :
    Motion.reindex π hp g ∈ rotationGroup h J' m := by
  obtain ⟨y, hy, rfl⟩ := hg
  refine ⟨Motion.reindex π hp y, ?_, (map_nsmul (reindexHom π hp) _ y).symm⟩
  intro i hi
  have hn : π.symm i ∉ J := fun hx => hi (by simpa using (hπ _).mpr hx)
  rw [Motion.reindex_apply, hy _ hn, map_zero]

/-- The additive equivalence used when transporting between two fibres. -/
noncomputable def reindexRotationGroup {J' : Set I} (π : Equiv.Perm I)
    (hp : ∀ i, h (π i) = h i) (hπ : ∀ i, π i ∈ J' ↔ i ∈ J) (m : ℕ) :
    rotationGroup h J m ≃+ rotationGroup h J' m where
  toFun g := ⟨_, reindex_mem_rotationGroup π hp hπ g.property⟩
  invFun g := ⟨_, reindex_mem_rotationGroup π.symm (Motion.inv_level hp)
    (fun i => by simpa using (hπ (π.symm i)).symm) g.property⟩
  left_inv g := by
    apply Subtype.ext
    change Motion.reindex π⁻¹ (Motion.inv_level hp) (Motion.reindex π hp g.val) = g.val
    have hr : ∀ i, h ((π⁻¹ * π) i) = h i := by simp
    rw [← Motion.reindex_mul _ _ _ _ hr]
    simp
  right_inv g := by
    apply Subtype.ext
    change Motion.reindex π hp (Motion.reindex π⁻¹ (Motion.inv_level hp) g.val) = g.val
    have hr : ∀ i, h ((π * π⁻¹) i) = h i := by simp
    rw [← Motion.reindex_mul _ _ _ _ hr]
    simp
  map_add' a b := Subtype.ext (Motion.reindex_add π hp a.val b.val)

@[simp] theorem reindexRotationGroup_val {J' : Set I} (π : Equiv.Perm I)
    (hp : ∀ i, h (π i) = h i) (hπ : ∀ i, π i ∈ J' ↔ i ∈ J) (m : ℕ)
    (k : rotationGroup h J m) :
    (reindexRotationGroup π hp hπ m k).val = Motion.reindex π hp k.val := rfl

end Halving.Support
