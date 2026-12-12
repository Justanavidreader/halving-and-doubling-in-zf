/- Paper reference: Halving-and-doubling.latex, §3.
Bounded label sets and countably many pinned indices generate the support filter. -/

import Mathlib.SetTheory.Cardinal.Continuum
import Halving.SupportExceptional
import OAI.SetTheory.PartitionConsistency.Forcing.HalvingTools

/-!
# Bounded supports in the symmetric system

The label set has cardinality at most 𝔠 and bounded levels. Only a
countable subset of its index labels may additionally pin the rotations.
The proof of normality uses the actual permutation action on labelled
cycles. Conjugating a motion transports pointwise fixation of an entire
cycle to pointwise fixation of its image cycle.
-/

namespace Halving.Support

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles
open scoped Cardinal
noncomputable section
universe u v w

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}

/-- Each side retains its own levels. -/
abbrev level (h : I → ℕ) (t : S → ℕ) : I ⊕ S → ℕ := Sum.elim h t

@[simp] theorem Motion.level_labels (g : Motion h t) (l : I ⊕ S) :
    level h t (g.labels l) = level h t l := by
  cases l with
  | inl i => exact g.levelI i
  | inr s => exact g.levelS s

/-- The indices whose labels belong to a specified set. -/
abbrev indices (J : Set (I ⊕ S)) : Set I := Sum.inl ⁻¹' J

/-- Bounds on the two parts of a basic support. -/
structure Admissible (h : I → ℕ) (t : S → ℕ) (J : Set (I ⊕ S)) (L : Set I) : Prop where
  small : #J ≤ 𝔠
  bounded : ∃ n, ∀ x ∈ J, level h t x ≤ n
  countable : L.Countable
  subset : L ⊆ indices J

variable {J J' : Set (I ⊕ S)} {L L' : Set I}

theorem Admissible.empty (h : I → ℕ) (t : S → ℕ) : Admissible h t ∅ ∅ :=
  ⟨by simp, ⟨0, by simp⟩, Set.countable_empty, Set.empty_subset _⟩

theorem Admissible.union (a : Admissible h t J L) (b : Admissible h t J' L') :
    Admissible h t (J ∪ J') (L ∪ L') := by
  obtain ⟨m, hm⟩ := a.bounded
  obtain ⟨n, hn⟩ := b.bounded
  refine ⟨(Cardinal.mk_union_le _ _).trans ((add_le_add a.small b.small).trans_eq
    (Cardinal.add_eq_self Cardinal.aleph0_le_continuum)),
    ⟨max m n, ?_⟩, a.countable.union b.countable, Set.union_subset_union a.subset b.subset⟩
  rintro x (hx|hx)
  · exact (hm x hx).trans (le_max_left _ _)
  · exact (hn x hx).trans (le_max_right _ _)

theorem Admissible.move (a : Admissible h t J L) (g : Motion h t) :
    Admissible h t (g.labels '' J) (g.permI '' L) := by
  obtain ⟨n, hn⟩ := a.bounded
  refine ⟨Cardinal.mk_image_le.trans a.small, ⟨n, ?_⟩, a.countable.image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [g.level_labels]; exact hn x hx
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨.inl i, a.subset hi, rfl⟩

/-- Fix the labels in J and the points of every cycle over L. This also
defines a subgroup for arbitrary J and L. -/
def fixOn (h : I → ℕ) (t : S → ℕ) (J : Set (I ⊕ S)) (L : Set I) :
    Subgroup (Motion h t) where
  carrier := {g | (∀ l ∈ J, g.labels l = l) ∧
    ∀ x : Point h, x.1 ∈ L → g • x = x}
  one_mem' := by simp
  mul_mem' := by
    rintro g k ⟨gj, gl⟩ ⟨kj, kl⟩
    constructor
    · intro l hl; rw [Motion.mul_labels, Equiv.Perm.mul_apply, kj l hl, gj l hl]
    · intro x hx; rw [mul_smul, kl x hx, gl x hx]
  inv_mem' := by
    rintro g ⟨gj, gl⟩
    constructor
    · intro l hl
      rw [Motion.inv_labels, Equiv.Perm.inv_def, Equiv.symm_apply_eq, gj l hl]
    · intro x hx; exact inv_smul_eq_iff.mpr (gl x hx).symm

theorem mem_fixOn {g : Motion h t} (hs : L ⊆ indices J) :
    g ∈ fixOn h t J L ↔ (∀ l ∈ J, g.labels l = l) ∧ ∀ i ∈ L, g.rot i = 0 := by
  constructor
  · rintro ⟨hj, hl⟩
    exact ⟨hj, fun i hi => ((g.smul_mk_fixed i 0).mp (hl ⟨i, 0⟩ hi)).2⟩
  · rintro ⟨hj, hl⟩
    refine ⟨hj, ?_⟩
    rintro ⟨i, x⟩ hi
    exact (g.smul_mk_fixed i x).mpr ⟨Sum.inl.inj (hj _ (hs hi)), hl i hi⟩

/-- Fix every label in J and every rotation there. For large J this
group need not itself belong to the support filter. -/
abbrev Fix (h : I → ℕ) (t : S → ℕ) (J : Set (I ⊕ S)) : Subgroup (Motion h t) :=
  fixOn h t J (indices J)

theorem mem_Fix {g : Motion h t} :
    g ∈ Fix h t J ↔ (∀ l ∈ J, g.labels l = l) ∧ ∀ i, Sum.inl i ∈ J → g.rot i = 0 :=
  mem_fixOn (Set.Subset.rfl)

theorem fixOn_union (h : I → ℕ) (t : S → ℕ) (J J' : Set (I ⊕ S)) (L L' : Set I) :
    fixOn h t (J ∪ J') (L ∪ L') = fixOn h t J L ⊓ fixOn h t J' L' := by
  ext g
  change ((∀ l ∈ J ∪ J', g.labels l = l) ∧ ∀ x : Point h, x.1 ∈ L ∪ L' → g • x = x) ↔
    ((∀ l ∈ J, g.labels l = l) ∧ ∀ x : Point h, x.1 ∈ L → g • x = x) ∧
    ((∀ l ∈ J', g.labels l = l) ∧ ∀ x : Point h, x.1 ∈ L' → g • x = x)
  simp only [Set.mem_union]; grind

private theorem conjugate_fixOn_le (g : Motion h t) (J : Set (I ⊕ S)) (L : Set I) :
    fixOn h t (g.labels '' J) (g.permI '' L) ≤
      (fixOn h t J L).map (MulAut.conj g).toMonoidHom := by
  intro k hk
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  constructor
  · intro l hl
    have he := hk.1 _ (Set.mem_image_of_mem g.labels hl)
    simp only [Motion.mul_labels, Motion.inv_labels, Equiv.Perm.mul_apply, he]
    simp
  · intro x hx
    have he := hk.2 (g • x) (Set.mem_image_of_mem g.permI hx)
    rw [mul_smul, mul_smul, he, inv_smul_smul]

/-- Exact transport of both parts of any support. -/
theorem conjugate_fixOn (g : Motion h t) (J : Set (I ⊕ S)) (L : Set I) :
    (fixOn h t J L).map (MulAut.conj g).toMonoidHom =
      fixOn h t (g.labels '' J) (g.permI '' L) := by
  refine le_antisymm ?_ (conjugate_fixOn_le g J L)
  rintro _ ⟨k, hk, rfl⟩
  change g * k * g⁻¹ ∈ _
  constructor
  · rintro _ ⟨l, hl, rfl⟩
    simp [hk.1 _ hl]
  · intro x hx
    have he : (g⁻¹ • x).1 ∈ L := by
      change g.permI.symm x.1 ∈ L
      exact Set.mem_image_equiv.mp hx
    rw [mul_smul, mul_smul, hk.2 _ he, smul_inv_smul]

/-- The upward closure of the support basis. -/
def supportFilter (h : I → ℕ) (t : S → ℕ) : Set (Subgroup (Motion h t)) :=
  {K | ∃ J L, Admissible h t J L ∧ fixOn h t J L ≤ K}

theorem isNormalFilter (h : I → ℕ) (t : S → ℕ) :
    SupportFilter.IsNormalFilter (supportFilter h t) := by
  refine ⟨⟨∅, ∅, Admissible.empty h t, le_top⟩, ?_, ?_, ?_⟩
  · rintro K M ⟨J, L, ha, hf⟩ hKM
    exact ⟨J, L, ha, hf.trans hKM⟩
  · rintro K M ⟨J, L, ha, hf⟩ ⟨J', L', hb, hk⟩
    refine ⟨_, _, ha.union hb, ?_⟩
    rw [fixOn_union]; exact inf_le_inf hf hk
  · rintro g K ⟨J, L, ha, hf⟩
    refine ⟨_, _, ha.move g, ?_⟩
    rw [← conjugate_fixOn]; exact Subgroup.map_mono hf


theorem Fix_antitone (h : I → ℕ) (t : S → ℕ) : Antitone (Fix h t) := by
  intro A B hAB g hg
  exact ⟨fun l hl => hg.1 l (hAB hl), fun x hx => hg.2 x (hAB hx)⟩

/-- A name fixed by a basic support is fixed by the corresponding full root. -/
theorem Fix_le (ha : Admissible h t J L) : Fix h t J ≤ fixOn h t J L :=
  fun _ hg => ⟨hg.1, fun x hx => hg.2 x (ha.subset hx)⟩

/-- Even when the full root is too large to pin every rotation,
the root can match any given support on a suitable finer basic subgroup. -/
theorem rootSupport {D : Set (I ⊕ S)} (hd : #D ≤ 𝔠)
    (hb : ∃ n, ∀ x ∈ D, level h t x ≤ n) :
    ∀ K ∈ supportFilter h t, ∃ H ∈ supportFilter h t, Fix h t D ≤ H ∧
      ∀ g ∈ H, ∃ k ∈ Fix h t D, k⁻¹ * g ∈ K := by
  rintro K ⟨J, L, ha, hf⟩
  have ad : Admissible h t D (L ∩ indices D) :=
    ⟨hd, hb, ha.countable.mono Set.inter_subset_left, Set.inter_subset_right⟩
  refine ⟨_, ⟨D, _, ad, le_rfl⟩, Fix_le ad, ?_⟩
  intro g hg
  obtain ⟨hgj, hgl⟩ := (mem_fixOn ad.subset).mp hg
  let a := Motion.spin t (-(restrict (indices D) g.rot))
  have hak : a ∈ K := by
    apply hf
    refine (mem_fixOn ha.subset).mpr ⟨?_, ?_⟩
    · simp [a]
    · intro i hi
      by_cases hdi : i ∈ indices D
      · simp [a, restrict_mem _ hdi, hgl i ⟨hi, hdi⟩]
      · simp [a, restrict_notMem _ hdi]
  refine ⟨g * a, mem_Fix.mpr ⟨?_, ?_⟩, ?_⟩
  · intro l hl; simpa [a] using hgj l hl
  · intro i hi
    have hj : g.permI i = i := Sum.inl.inj (hgj _ hi)
    rw [Motion.mul_rot_fixed _ _ hj]
    simp [a, restrict_mem _ (show i ∈ indices D from hi)]
  · simpa using K.inv_mem hak

theorem high_mem_fixOn (ha : Admissible h t J L) {i : I} (hi : i ∉ L) (n : ℕ) :
    Motion.high h t i n ∈ fixOn h t J L := by
  refine (mem_fixOn ha.subset).mpr ⟨by simp, ?_⟩
  intro j hj
  rw [Motion.high_rot_apply, step_other (show j ≠ i from fun e => hi (e ▸ hj))]

/-- Every support subgroup admits the high-cycle moves above one uniform bound.
The marker bound may also be enlarged independently of the support bound. -/
theorem high_mem_eventually {K : Subgroup (Motion h t)} (hK : K ∈ supportFilter h t) :
    ∃ m, ∀ i, m < h i → ∀ n, Motion.high h t i n ∈ K := by
  obtain ⟨J, L, ha, hf⟩ := hK
  obtain ⟨m, hm⟩ := ha.bounded
  exact ⟨m, fun i hi n =>
    hf (high_mem_fixOn ha (fun hL => hi.not_ge (hm _ (ha.subset hL))) n)⟩

theorem bot_not_mem (hu : ∀ m, ∃ i, m < h i) (t : S → ℕ) :
    (⊥ : Subgroup (Motion h t)) ∉ supportFilter h t := by
  intro hbot
  obtain ⟨m, hm⟩ := high_mem_eventually hbot
  obtain ⟨i, hi⟩ := hu m
  exact Motion.high_moves t hi 0 (by rw [Subgroup.mem_bot.mp (hm i hi m), one_smul])

/-- The symmetric system of a condition action with precisely our normal filter. -/
def system {P : Type w} [PartialOrder P] (r : Motion h t →* (P ≃o P)) :
    SymmetricSystem.{w} P (Motion h t) :=
  SymmetricSystem.ofOrderAction r (supportFilter h t) (isNormalFilter h t)

variable {P : Type w} [PartialOrder P] (r : Motion h t →* (P ≃o P))

@[simp] theorem system_move (g : Motion h t) (p : P) :
    (system r).move g p = r g p :=
  SymmetricSystem.move_ofOrderAction r _ _ g p

theorem name_support (σ : (system r).Name) :
    ∃ J L, Admissible h t J L ∧ ∀ g ∈ fixOn h t J L, g • σ = σ := by
  obtain ⟨J, L, ha, hf⟩ := σ.hs.symmetric
  exact ⟨J, L, ha, fun g hg => Subtype.ext (MulAction.mem_stabilizer_iff.mp (hf hg))⟩


/-- The rotation action on names is the restriction of the full group action. -/
instance nameSpinAction : AddAction (Rotation h) (system r).Name where
  vadd g σ := Motion.spin t g • σ
  zero_vadd σ := one_smul (Motion h t) σ
  add_vadd g k σ := by
    change Motion.spin t (g + k) • σ = Motion.spin t g • Motion.spin t k • σ
    rw [Motion.spin_add, mul_smul]

theorem name_vadd (a : Rotation h) (σ : (system r).Name) :
    a +ᵥ σ = Motion.spin t a • σ := rfl

theorem name_exceptional_countable (W : Set I) (σ : (system r).Name) :
    (exceptional h W σ).Countable := by
  obtain ⟨J, L, ha, hf⟩ := name_support r σ
  refine exceptional_countable ha.countable (fun a hzero => hf _ ?_)
  exact (mem_fixOn ha.subset).mpr ⟨by simp, hzero⟩

theorem high_fixes_name (σ : (system r).Name) :
    ∃ m, ∀ i, m < h i → ∀ n, Motion.high h t i n • σ = σ := by
  obtain ⟨J, L, ha, hf⟩ := name_support r σ
  have hK : fixOn h t J L ∈ supportFilter h t := ⟨_, _, ha, le_rfl⟩
  obtain ⟨m, hm⟩ := high_mem_eventually hK
  exact ⟨m, fun i hi n => hf _ (hm i hi n)⟩

end
end Halving.Support
