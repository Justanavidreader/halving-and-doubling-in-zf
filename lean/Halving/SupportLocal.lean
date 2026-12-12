/- Paper reference: Halving-and-doubling.latex, §3.
Pure-permutation locality agrees with fixation by the larger root group. -/

import Halving.SupportGeometry

/-!
# Pure permutations and locality

For a diagram whose label set is small, fixing a hereditarily symmetric
name by pure permutations is equivalent to fixing it by the larger root
group. A putative exceptional site outside the diagram can be moved off
the countable set pinned by a support of the name.
-/

namespace Halving.Support

open Halving.Cycles
open scoped Cardinal
noncomputable section
universe u v
variable {I S : Type u} {h : I → ℕ} {t : S → ℕ} {J : Set (I ⊕ S)}

/-- The permutation group at a root, without rotations. -/
def purePerms (h : I → ℕ) (t : S → ℕ) (J : Set (I ⊕ S)) : Subgroup (Motion h t) where
  carrier := {g | g.rot = 0 ∧ ∀ l ∈ J, g.labels l = l}
  one_mem' := by simp
  mul_mem' := by
    rintro g k ⟨gz,gj⟩ ⟨kz,kj⟩
    constructor
    · rw [Motion.mul_rot, gz, kz, Motion.reindex_zero, add_zero]
    · intro l hl; rw [Motion.mul_labels, Equiv.Perm.mul_apply, kj l hl, gj l hl]
  inv_mem' := by
    rintro g ⟨gz,gj⟩
    constructor
    · rw [Motion.inv_rot, gz, Motion.reindex_zero, neg_zero]
    · intro l hl
      rw [Motion.inv_labels, Equiv.Perm.inv_def, Equiv.symm_apply_eq, gj l hl]

theorem purePerms_le_Fix (h : I → ℕ) (t : S → ℕ) (J : Set (I ⊕ S)) :
    purePerms h t J ≤ Fix h t J := by
  rintro g ⟨hz,hj⟩
  exact mem_Fix.mpr ⟨hj, by simp [hz]⟩

theorem purePerms_pin (g : purePerms h t J) {i : I} (hi : i ∈ indices J) :
    g.val.permI i = i := Sum.inl.inj (g.property.2 _ hi)

theorem move_site (hi : LargeLevels h) (t : S → ℕ)
    (hJ : #J ≤ ℵ₁) {i : I} (hiJ : i ∉ indices J)
    {L : Set I} (hL : L.Countable) :
    ∃ g ∈ purePerms h t J, g.permI i ∉ L := by
  have ha : #(indices J) ≤ ℵ₁ :=
    (Cardinal.mk_preimage_of_injective _ _ Sum.inl_injective).trans hJ
  have hv : #({i} ∪ indices J : Set I) ≤ ℵ₁ :=
    Halving.Locality.small_union (by rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph _)) ha
  have hy : #L ≤ ℵ₁ := (Cardinal.mk_le_aleph0_iff.mpr hL).trans (Cardinal.aleph0_le_aleph _)
  obtain ⟨π, hp, hA, _, hf⟩ := placePool h hi id Function.injective_id
    (A := indices J) (B := indices J) Set.subset_union_right Set.subset_union_right
    hv hy 1 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ e => e)
  refine ⟨Motion.relabel π (1 : Equiv.Perm S) hp (t := t) (fun _ => rfl), ⟨rfl,?_⟩,
    hf i (Or.inl rfl) hiJ hiJ⟩
  rintro (j|s) hj
  · exact congrArg Sum.inl (hA j hj)
  · rfl

variable {P : Type v} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
  {σ : (system r).Name}

/-- At a local name the intrinsic exceptional set lies within the diagram. -/
theorem exceptional_local (hi : LargeLevels h) (hJ : #J ≤ ℵ₁)
    (hσ : ∀ g ∈ purePerms h t J, g • σ = σ) (W : Set I) :
    exceptional h W σ ⊆ indices J := by
  obtain ⟨X,L,hXL,hf⟩ := name_support r σ
  rintro i ⟨_,a,ha,hn⟩
  by_contra hne
  obtain ⟨g,hg,hgi⟩ := move_site hi t hJ hne hXL.countable
  let b := Motion.reindex g.permI g.levelI a
  have hb : Motion.spin t b ∈ fixOn h t X L := by
    refine (mem_fixOn hXL.subset).mpr ⟨by simp, ?_⟩
    intro j hj
    have hji : g.permI.symm j ≠ i := fun e =>
      hgi ((g.permI.symm_apply_eq.mp e) ▸ hj)
    rw [Motion.spin_rot, Motion.reindex_apply, ha _ hji, map_zero]
  apply hn
  rw [name_vadd]
  apply MulAction.injective g
  change g • (Motion.spin t a • σ) = g • σ
  rw [← mul_smul, Motion.mul_spin, mul_smul, hσ g hg]
  exact hf _ hb

/-- Pure permutation locality suffices for the full root used in the
mixture and decision arguments. -/
theorem local_iff_pure (hi : LargeLevels h) (hJ : #J ≤ ℵ₁) (σ : (system r).Name) :
    (∀ g ∈ Fix h t J, g • σ = σ) ↔ ∀ g ∈ purePerms h t J, g • σ = σ := by
  refine ⟨fun hf g hg => hf g (purePerms_le_Fix _ _ _ hg), ?_⟩
  intro hp g hg
  let π := Motion.relabel g.permI g.permS g.levelI g.levelS
  have hπ : π ∈ purePerms h t J := ⟨rfl,hg.1⟩
  have hv : g.rot +ᵥ σ = σ := vadd_eq_of_vanish (W := Set.univ) (by simp)
    (fun _ hmem => (mem_Fix.mp hg).2 _ (exceptional_local hi hJ hp _ hmem))
  calc
    g • σ = (Motion.spin t g.rot * π) • σ := by rw [show Motion.spin t g.rot * π = g from g.factor]
    _ = σ := by rw [mul_smul, hp π hπ]; exact hv

/-- The action on a local name factors through restriction to its indices. -/
theorem restrict_local (hσ : ∀ g ∈ Fix h t J, g • σ = σ) (a : Rotation h) :
    restrict (indices J) a +ᵥ σ = a +ᵥ σ := by
  have he : exceptional h Set.univ σ ⊆ indices J := by
    rintro i ⟨_,b,hb,hn⟩
    by_contra hi
    have hm : Motion.spin t b ∈ Fix h t J := by
      exact mem_Fix.mpr ⟨by simp, fun j hj => hb j (fun e => hi (e ▸ hj))⟩
    exact hn (hσ _ hm)
  exact vadd_eq_of_agree (W := Set.univ) (by simp) (by simp)
    (fun _ hi => restrict_mem a (he hi))

/-- All rotations preserve locality at the same diagram. -/
theorem local_vadd (hσ : ∀ g ∈ Fix h t J, g • σ = σ) (a : Rotation h) :
    ∀ g ∈ Fix h t J, g • (a +ᵥ σ) = a +ᵥ σ := by
  let f := Motion.spin t a
  have hm : (Fix h t J).map (MulAut.conj f).toMonoidHom = Fix h t J := by
    rw [conjugate_Fix]
    simp [f]
  intro g hg
  rw [← hm, Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hg
  have he := hσ _ hg
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at he
  exact he

end
end Halving.Support
