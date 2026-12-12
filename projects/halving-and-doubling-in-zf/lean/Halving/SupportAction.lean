/- Paper reference: Halving-and-doubling.latex, §3.
Permutations and reduced rotations act on countable forcing conditions. -/

import Halving.CopyingConditions
import Halving.Support

/-!
# Action on countable forcing conditions

The data coordinate is a product of two countable partial assignments.
Relabellings act on both domains. A rotation translates the table values
after reduction at the level of the corresponding marker. This gives an
order action, which can be paired with that on the diagram coordinate.
-/

namespace Halving.Support

open Halving.Cycles
open Halving.PartialAssignment
noncomputable section
universe u v w x
variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}

/-- Partial assignments of bits, one bit-string per label. -/
abbrev Bits (I : Type u) (S : Type v) (B : Type w) :=
  PartialAssignment (fun _ : (I ⊕ S) × B => Bool)

/-- Partial assignments of cyclic residues. -/
abbrev PartialTable (h : I → ℕ) (t : S → ℕ) :=
  PartialAssignment (fun p : I × S => Entry h t p.1 p.2)

/-- The first forcing factor. The bit positions are indexed by B. -/
abbrev DataPoset (h : I → ℕ) (t : S → ℕ) (B : Type w) :=
  Bits I S B × PartialTable h t

namespace Motion

/-- Reindex the bit strings while leaving their entries intact. -/
def moveBits (g : Motion h t) (B : Type w) : Bits I S B ≃o Bits I S B :=
  reindexOrderIso (Equiv.prodCongr g.labels (Equiv.refl B)) (fun _ => Equiv.refl _)

theorem moveBits_val {B : Type w} (g : Motion h t) (p : Bits I S B)
    (l : I ⊕ S) (b : B) :
    (g.moveBits B p).val (l, b) = p.val (g.labels.symm l, b) := by
  simp [moveBits]

def bitsAction (h : I → ℕ) (t : S → ℕ) (B : Type w) :
    Motion h t →* (Bits I S B ≃o Bits I S B) where
  toFun g := g.moveBits B
  map_one' := by
    apply OrderIso.ext; funext p
    apply PartialAssignment.ext; rintro ⟨l,b⟩
    change (moveBits 1 B p).val (l,b) = p.val (l,b)
    rw [moveBits_val, one_labels]; rfl
  map_mul' g k := by
    apply OrderIso.ext; funext p
    apply PartialAssignment.ext; rintro ⟨l,b⟩
    change ((g * k).moveBits B p).val (l,b) = (g.moveBits B (k.moveBits B p)).val (l,b)
    rw [moveBits_val, moveBits_val, moveBits_val, mul_labels]
    rfl

@[simp] theorem bitsAction_apply {B : Type w} (g : Motion h t) (p : Bits I S B)
    (l : I ⊕ S) (b : B) :
    (bitsAction h t B g p).val (g.labels l, b) = p.val (l, b) := by
  rw [show bitsAction h t B g = g.moveBits B from rfl, moveBits_val, Equiv.symm_apply_apply]

/-- Move the table's domain and transport its entries in the new coordinates. -/
def movePartialTable (g : Motion h t) : PartialTable h t ≃o PartialTable h t :=
  reindexOrderIso (Equiv.prodCongr g.permI g.permS) (fun p =>
    (change (congrArg₂ min (g.levelI_symm p.1) (g.levelS_symm p.2))).toEquiv.trans
      (Equiv.addRight (reduce _ _ (g.rot p.1))))

theorem movePartialTable_val (g : Motion h t) (p : PartialTable h t) (i : I) (s : S) :
    (g.movePartialTable p).val (i, s) =
    (p.val (g.permI.symm i, g.permS.symm s)).map (fun x =>
      change (congrArg₂ min (g.levelI_symm i) (g.levelS_symm s)) x + reduce _ _ (g.rot i)) := by
  unfold movePartialTable
  erw [reindexOrderIso_apply, val_reindex]
  rfl

theorem movePartialTable_apply (g : Motion h t) (p : PartialTable h t) (i : I) (s : S) :
    (g.movePartialTable p).val (g.permI i, g.permS s) = (p.val (i, s)).map (fun x =>
      change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) x +
        reduce _ _ (g.rot (g.permI i))) := by
  rw [movePartialTable_val]
  suffices ∀ (j : I) (r : S)
      (e : min (h j) (t r) = min (h (g.permI i)) (t (g.permS s))),
      j = i → r = s →
      (p.val (j,r)).map (fun x => change e x + reduce _ _ (g.rot (g.permI i))) =
      (p.val (i,s)).map (fun x =>
        change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) x +
          reduce _ _ (g.rot (g.permI i))) from
    this _ _ _ (g.permI.symm_apply_apply i) (g.permS.symm_apply_apply s)
  rintro j r e rfl rfl
  rfl

def tableAction (h : I → ℕ) (t : S → ℕ) :
    Motion h t →* (PartialTable h t ≃o PartialTable h t) where
  toFun := movePartialTable
  map_one' := by
    apply OrderIso.ext; funext p
    apply PartialAssignment.ext; rintro ⟨i,s⟩
    change (movePartialTable 1 p).val (i,s) = p.val (i,s)
    rw [movePartialTable_val]
    change (p.val (i,s)).map (fun x => x + reduce _ _ 0) = _
    simp
  map_mul' g k := by
    apply OrderIso.ext; funext p
    apply PartialAssignment.ext; rintro ⟨i,s⟩
    change ((g * k).movePartialTable p).val (i,s) =
      (g.movePartialTable (k.movePartialTable p)).val (i,s)
    obtain ⟨j, rfl⟩ := (g * k).permI.surjective i
    obtain ⟨r, rfl⟩ := (g * k).permS.surjective s
    rw [movePartialTable_apply]
    simp only [mul_permI, mul_permS, Equiv.Perm.mul_apply, movePartialTable_apply,
      mul_rot_at, Option.map_map]
    apply congrArg (fun f => (p.val (j,r)).map f)
    funext x
    simp only [Function.comp_apply, map_add, change_trans]
    erw [map_add (reduce _ _),
      reduce_change (g.levelI (k.permI j)).symm (g.levelS (k.permS r)).symm,
      add_comm (reduce _ _ (g.rot _)), add_assoc]
    rfl

theorem tableAction_apply (g : Motion h t) (p : PartialTable h t) (i : I) (s : S) :
    (tableAction h t g p).val (g.permI i, g.permS s) = (p.val (i, s)).map (fun x =>
      change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) x +
        reduce _ _ (g.rot (g.permI i))) :=
  movePartialTable_apply g p i s

/-- Combine actions on independent forcing factors. -/
def combine {P : Type w} {D : Type x} [PartialOrder P] [PartialOrder D]
    (p : Motion h t →* (P ≃o P)) (d : Motion h t →* (D ≃o D)) :
    Motion h t →* (P × D ≃o P × D) where
  toFun g := OrderIso.prodCongr (p g) (d g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g k := by rw [map_mul, map_mul]; rfl

def dataAction (h : I → ℕ) (t : S → ℕ) (B : Type w) :
    Motion h t →* (DataPoset h t B ≃o DataPoset h t B) :=
  combine (bitsAction h t B) (tableAction h t)

def productAction (B : Type w) {D : Type x} [PartialOrder D]
    (d : Motion h t →* (D ≃o D)) :
    Motion h t →* (DataPoset h t B × D ≃o DataPoset h t B × D) :=
  combine (dataAction h t B) d

variable {B : Type w} {D : Type x} [PartialOrder D]

@[simp] theorem dataAction_apply (g : Motion h t) (p : DataPoset h t B) :
    dataAction h t B g p = (bitsAction h t B g p.1, tableAction h t g p.2) := rfl

@[simp] theorem productAction_apply (d : Motion h t →* (D ≃o D)) (g : Motion h t)
    (p : DataPoset h t B × D) :
    productAction B d g p = (dataAction h t B g p.1, d g p.2) := rfl

end Motion
end
end Halving.Support
