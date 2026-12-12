/- Paper reference: Halving-and-doubling.latex, §7.
Root labels and marker tables are read coherently under changes of placement. -/

import Halving.Codes
import Halving.Support
import Halving.CyclesCovariance

/-!
# Reading the labels and marker table at actual placements

The geometry used here consists of labelled diagrams with two distinguished
roots. The permutation part of each permitted motion acts on their order.
All marker readings are taken from a single incidence table. Transport of
that table and the conjugation of rotations use the same change of coordinates.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v g d

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}
variable {G : Type g} [Group G] {D : Type d} [PartialOrder D]
variable {L : Set I}

/-- Diagrams labelled by sites and markers. The group `G` is the group of
permitted permutations, with zero rotation. Two permutations agree on a
placed diagram exactly when they agree on every label of its source. -/
structure Layout (h : I → ℕ) (t : S → ℕ) (L : Set I)
    (G : Type g) [Group G] (D : Type d) [PartialOrder D] where
  perm : G →* Motion h t
  pure : ∀ p, (perm p).rot = 0
  pin : ∀ p i, i ∈ L → (perm p).permI i = i
  act : G →* (D ≃o D)
  labels : D → Set (I ⊕ S)
  anti : Antitone labels
  image : ∀ p d, labels (act p d) = (perm p).labels '' labels d
  agree : ∀ p k d, act p d = act k d ↔
    ∀ l ∈ labels d, (perm p).labels l = (perm k).labels l
  root : D → I × S
  recover : ∀ d, Set.InjOn root (Set.Ici d)
  marker_anti : Antitone (fun d => t (root d).2)
  root_mem : ∀ d, Sum.inr (root d).2 ∈ labels d
  root_move : ∀ p d, root (act p d) =
    ((perm p).permI (root d).1, (perm p).permS (root d).2)

/-- Coordinates of a rotation when pulled back through a placement. -/
def pull (p : Motion h t) (g : Rotation h) : Rotation h :=
  Motion.reindex (p⁻¹).permI (p⁻¹).levelI g

theorem pull_spin (p : Motion h t) (g : Rotation h) :
    Motion.spin t g * p = p * Motion.spin t (pull p g) := by
  have e : p⁻¹ * Motion.spin t g = Motion.spin t (pull p g) * p⁻¹ :=
    Motion.mul_spin _ _
  calc
    _ = p * (p⁻¹ * Motion.spin t g) * p := by rw [mul_inv_cancel_left]
    _ = _ := by rw [e, mul_assoc p, mul_assoc, inv_mul_cancel, mul_one]

theorem pull_pin {p : Motion h t} {g : Rotation h} {i : I}
    (hp : p.permI i = i) (hg : g i = 0) : pull p g i = 0 := by
  have eq : (p⁻¹).permI i = i := p.permI.symm_apply_eq.mpr hp.symm
  rw [pull, Motion.reindex_fixed _ _ _ eq, hg]

/-- Two pure placements that agree on a site and marker pull back the
same entry, including the dependent cyclic coordinate. -/
theorem pull_entry {p k : Motion h t} {i : I} {s : S}
    (hp : p.rot = 0) (hk : k.rot = 0) (hi : p.permI i = k.permI i)
    (hs : p.permS s = k.permS s) (f : Table h t) :
    moveTable p⁻¹ f i s = moveTable k⁻¹ f i s := by
  have zp : (p⁻¹).rot = 0 := by rw [Motion.inv_rot, hp, Motion.reindex_zero, neg_zero]
  have zk : (k⁻¹).rot = 0 := by rw [Motion.inv_rot, hk, Motion.reindex_zero, neg_zero]
  simp only [moveTable, zp, zk, DFinsupp.zero_apply, map_zero, add_zero]
  suffices ∀ (j : I) (r : S) (u : min (h j) (t r) = min (h i) (t s)),
      j = k.permI i → r = k.permS s → change u (f j r) =
        change (congrArg₂ min (k.levelI i) (k.levelS s)) (f (k.permI i) (k.permS s)) from
    this _ _ _ hi hs
  rintro _ _ _ rfl rfl
  rfl

/-- Multiplication on the left by the pure permutation part gives the new
placement. Pulling back the remaining rotation changes the old table by a shift. -/
theorem pull_shift (a p : Motion h t) (g : Rotation h) (f : Table h t) :
    moveTable (a * p)⁻¹ (moveTable (Motion.spin t g * a) f) =
      shift (pull (a * p) g) (moveTable p⁻¹ f) := by
  have mul : (a * p)⁻¹ * (Motion.spin t g * a) =
      Motion.spin t (pull (a * p) g) * p⁻¹ := by
    rw [← mul_assoc, Motion.mul_spin]
    change Motion.spin t (pull (a * p) g) * (a * p)⁻¹ * a = _
    rw [mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [← moveTable_mul, mul, moveTable_mul, moveTable_spin]

namespace Layout

variable (R : Layout h t L G D) {A B : Set D}

/-- Tail compatibility follows from antitonicity of the label sets. -/
def rename : Relabelling G D where
  act := R.act
  mul g k d := by rw [map_mul]; rfl
  subdiagram {g k d} he e hde :=
    (R.agree g k e).mpr (fun l hl => (R.agree g k d).mp he l (R.anti hde hl))

abbrev Place (A B : Set D) := R.rename.Place A B

/-- The sites available for use at a diagram. -/
def available (d : D) := indices (R.labels d) \ L

theorem available_anti : Antitone R.available :=
  fun _ _ hde _ h' => ⟨R.anti hde h'.1, h'.2⟩

/-- The sites in every diagram of one ideal, with the pinned sites removed. -/
def core (B : Set D) := ⋂ d ∈ B, R.available d

theorem core_subset {d : D} (hd : d ∈ B) : R.core B ⊆ R.available d :=
  Set.iInter₂_subset d hd

theorem available_move (p : G) (d : D) (i : I) :
    (R.perm p).permI i ∈ R.available (R.act p d) ↔ i ∈ R.available d := by
  have hp : (R.perm p).permI i ∈ L ↔ i ∈ L := by
    constructor
    · intro hi
      exact ((R.perm p).permI.injective (R.pin p _ hi)) ▸ hi
    · intro hi
      rwa [R.pin p _ hi]
  change Sum.inl ((R.perm p).permI i) ∈ R.labels (R.act p d) ∧ _ ↔ _
  rw [R.image, ← Motion.labels_inl, Set.mem_image_equiv, Equiv.symm_apply_apply, hp]
  rfl

theorem core_move (p : R.Place A B) (i : I) :
    (R.perm p.val).permI i ∈ R.core B ↔ i ∈ R.core A := by
  simp only [core, Set.mem_iInter]
  constructor
  · intro h' d hd
    exact (R.available_move p.val d i).mp (h' _ ((p.property _).mpr hd))
  · intro h' d hd
    obtain ⟨r, rfl⟩ := (R.act p.val).surjective d
    exact (R.available_move p.val r i).mpr (h' _ ((p.property _).mp hd))

/-- The two generic bit strings at the identity arrows. -/
def rootBits (a : I ⊕ S → Cut → Bool) (d : D) (b : Cut) :=
  (a (.inl (R.root d).1) b, a (.inr (R.root d).2) b)

theorem rootBits_inj {a : I ⊕ S → Cut → Bool} (ha : Function.Injective a) (d : D) :
    Set.InjOn (R.rootBits a) (Set.Ici d) :=
  paired_roots_injective (R.recover d)
    (a := fun i => a (.inl i)) (b := fun s => a (.inr s))
    (fun _ _ he => Sum.inl.inj (ha he)) (fun _ _ he => Sum.inr.inj (ha he))

theorem rootBits_move (a : I ⊕ S → Cut → Bool) (k : G) (g : Rotation h) (d : D) :
    R.rootBits (moveLabels (Motion.spin t g * R.perm k) a) (R.act k d) =
      R.rootBits a d := by
  funext b
  simp only [rootBits, R.root_move, ← Motion.labels_inl, ← Motion.labels_inr]
  have eq (l : I ⊕ S) :
      moveLabels (Motion.spin t g * R.perm k) a ((R.perm k).labels l) = a l :=
    moveLabels_apply (Motion.spin t g * R.perm k) _ _
  rw [eq, eq]

end Layout
end
end Halving.Codes
