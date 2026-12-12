/- Paper reference: Halving-and-doubling.latex, §§2–3.
Permutations act on two independent labelled diagrams. -/

import Halving.DiagramsPoset
import Halving.Support

/-!
# Relabelling diagrams by support motions

The two coordinates are relabelled separately by the permutations in a motion.
Rotations do not enter the diagram action. Agreement of two positions in an
orbit is exactly agreement of the permutations on all labels of the diagram.
-/

namespace Halving.Diagrams.Levels

open Halving.Support
open scoped Cardinal

universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- The bound on the number of positions in one diagram. -/
def SmallArrows (C : Levels.{u}) (bound : Cardinal.{u} := ℵ₁) : Prop :=
  ∀ k, #(C.Arrow k) ≤ bound

namespace Diagram

variable (π τ : Equiv.Perm I)
  (hp : ∀ i, h (π i) = h i) (ht : ∀ i, h (τ i) = h i)

/-- Relabel the diagram without changing its positions. -/
def rename (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) (r : C.Diagram h) : C.Diagram h where
  level := r.level
  lab a := π (r.lab a)
  inj := π.injective.comp r.inj
  grade a := (hp _).trans (r.grade a)

theorem rename_sub (r : C.Diagram h) (a : C.Arrow r.level) :
    (r.sub a).rename π hp = (r.rename π hp).sub a := rfl

theorem rename_mono : Monotone (rename (C := C) π hp) := by
  rintro r _ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

theorem rename_cancel (r : C.Diagram h) :
    (r.rename π hp).rename π.symm (Motion.inv_level hp) = r := by
  cases r
  simp [rename]

theorem rename_eq (r : C.Diagram h) :
    r.rename π hp = r.rename τ ht ↔ ∀ i ∈ r.labels, π i = τ i := by
  constructor
  · rintro e _ ⟨a, rfl⟩
    change (r.rename π hp).lab a = (r.rename τ ht).lab a
    cases r with
    | mk n f inj grade =>
      simp only [rename, Diagram.mk.injEq, heq_eq_eq] at e
      exact congrFun e.2 a
  · intro e
    have w : (fun a => π (r.lab a)) = (fun a => τ (r.lab a)) :=
      funext fun a => e _ ⟨a, rfl⟩
    simp only [rename, w]

def renameIso (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) :
    C.Diagram h ≃o C.Diagram h where
  toFun := rename π hp
  invFun := rename π.symm (Motion.inv_level hp)
  left_inv := rename_cancel π hp
  right_inv r := rename_cancel (C := C) π.symm (Motion.inv_level hp) r
  map_rel_iff' := by
    intro r s
    constructor
    · intro e
      change r.rename π hp ≤ s.rename π hp at e
      have b := rename_mono π.symm (Motion.inv_level hp) e
      rwa [rename_cancel, rename_cancel] at b
    · exact fun e => rename_mono π hp e

end Diagram

namespace Condition

variable (π τ : Equiv.Perm I)
  (hp : ∀ i, h (π i) = h i) (ht : ∀ i, h (τ i) = h i)

def rename (C : Levels.{u}) (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) :
    C.Condition h ≃o C.Condition h := (Diagram.renameIso π hp).withTopCongr

@[simp] theorem rename_coe (r : C.Diagram h) :
    rename C π hp r = (r.rename π hp : C.Condition h) := rfl

theorem rename_eq (r : C.Condition h) :
    rename C π hp r = rename C τ ht r ↔ ∀ i ∈ labels r, π i = τ i := by
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe r => simpa only [rename_coe, WithTop.coe_eq_coe, labels_coe] using
      r.rename_eq π τ hp ht

theorem rename_one (r : C.Condition h) :
    rename C 1 (fun _ => rfl) r = r := by
  induction r using WithTop.recTopCoe with
  | top => rfl
  | coe r => rfl

theorem rename_mul (r : C.Condition h) :
    rename C (π * τ) (fun i => (hp _).trans (ht i)) r = rename C π hp (rename C τ ht r) := by
  induction r using WithTop.recTopCoe with
  | top => rfl
  | coe r => rfl

theorem labels_move (r : C.Condition h) : labels (rename C π hp r) = π '' labels r := by
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe r => exact Set.range_comp π r.lab

theorem small (sm : C.SmallArrows 𝔠) (r : C.Condition h) : #(labels r) ≤ 𝔠 := by
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe r => exact Cardinal.mk_range_le.trans (sm r.level)

theorem bounded (r : C.Condition h) : ∃ n, ∀ i ∈ labels r, h i ≤ n := by
  induction r using WithTop.recTopCoe with
  | top => exact ⟨0, by simp⟩
  | coe r => exact ⟨r.level, r.bound⟩

end Condition

variable (C)

/-- The action on the product of the two diagram orders. -/
def onD (h : I → ℕ) (t : J → ℕ) : Motion h t →* (C.Pair h t ≃o C.Pair h t) where
  toFun g := (Condition.rename C g.permI g.levelI).prodCongr
    (Condition.rename C g.permS g.levelS)
  map_one' := OrderIso.ext (funext fun r =>
    Prod.ext (Condition.rename_one r.1) (Condition.rename_one r.2))
  map_mul' g k := OrderIso.ext (funext fun r => Prod.ext
    (Condition.rename_mul _ _ g.levelI k.levelI r.1)
    (Condition.rename_mul _ _ g.levelS k.levelS r.2))

/-- Labels on the two sides are disjoint by their tags. -/
def labels (r : C.Pair h t) : Set (I ⊕ J) :=
  Sum.inl '' Condition.labels r.1 ∪ Sum.inr '' Condition.labels r.2

@[simp] theorem inl_mem_labels (r : C.Pair h t) (i : I) :
    Sum.inl i ∈ C.labels r ↔ i ∈ Condition.labels r.1 := by simp [labels]

@[simp] theorem inr_mem_labels (r : C.Pair h t) (j : J) :
    Sum.inr j ∈ C.labels r ↔ j ∈ Condition.labels r.2 := by simp [labels]

theorem labels_anti : Antitone (C.labels (h := h) (t := t)) :=
  fun _ _ a => Set.union_subset_union (Set.image_mono (Condition.labels_anti a.1))
    (Set.image_mono (Condition.labels_anti a.2))

theorem labels_small (sm : C.SmallArrows 𝔠) (r : C.Pair h t) : #(C.labels r) ≤ 𝔠 := by
  apply (Cardinal.mk_union_le _ _).trans
  exact (add_le_add (Cardinal.mk_image_le.trans (Condition.small sm r.1))
    (Cardinal.mk_image_le.trans (Condition.small sm r.2))).trans
    (Cardinal.add_eq_self Cardinal.aleph0_le_continuum).le

theorem labels_bounded (r : C.Pair h t) : ∃ n, ∀ x ∈ C.labels r, level h t x ≤ n := by
  obtain ⟨a, ha⟩ := Condition.bounded r.1
  obtain ⟨b, hb⟩ := Condition.bounded r.2
  refine ⟨max a b, ?_⟩
  rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact (ha i hi).trans (le_max_left _ _)
  · exact (hb j hj).trans (le_max_right _ _)

theorem labels_move (g : Motion h t) (r : C.Pair h t) :
    C.labels (C.onD h t g r) = g.labels '' C.labels r := by
  change Sum.inl '' Condition.labels (Condition.rename C g.permI g.levelI r.1) ∪
    Sum.inr '' Condition.labels (Condition.rename C g.permS g.levelS r.2) = _
  rw [Condition.labels_move, Condition.labels_move, labels, Set.image_union]
  simp only [Set.image_image, Motion.labels_inl, Motion.labels_inr]

theorem onD_agree (g k : Motion h t) (r : C.Pair h t) :
    C.onD h t g r = C.onD h t k r ↔ ∀ x ∈ C.labels r, g.labels x = k.labels x := by
  rw [Prod.ext_iff]
  change (Condition.rename C g.permI g.levelI r.1 = Condition.rename C k.permI k.levelI r.1 ∧
    Condition.rename C g.permS g.levelS r.2 = Condition.rename C k.permS k.levelS r.2) ↔ _
  rw [Condition.rename_eq, Condition.rename_eq]
  constructor
  · rintro ⟨e, f⟩ (i | j) he
    · exact congrArg Sum.inl (e i ((C.inl_mem_labels r _).mp he))
    · exact congrArg Sum.inr (f j ((C.inr_mem_labels r _).mp he))
  · exact fun e => ⟨fun i hi => Sum.inl.inj (e _ ((C.inl_mem_labels r i).mpr hi)),
      fun j hj => Sum.inr.inj (e _ ((C.inr_mem_labels r j).mpr hj))⟩

theorem fixedD (r : C.Pair h t) (g : Motion h t)
    (e : ∀ x ∈ C.labels r, g.labels x = x) : C.onD h t g r = r := by
  have f : C.onD h t g r = C.onD h t 1 r :=
    (C.onD_agree g 1 r).mpr (by rintro (_ | _) hi <;> exact e _ hi)
  simpa using f

end Halving.Diagrams.Levels
