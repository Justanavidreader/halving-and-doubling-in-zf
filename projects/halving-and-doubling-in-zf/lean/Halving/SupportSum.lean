/- Paper reference: Halving-and-doubling.latex, §3.
A disjoint sum packages bit and incidence data as one partial assignment. -/

import Halving.SupportAction
import Halving.CopyingSum

/-!
# The first forcing factor as one countable partial assignment

Regroup bit coordinates and table coordinates by the order isomorphism
for a disjoint sum. This lets both presentations use the same action.
-/

namespace Halving.Support

open Halving.Cycles Halving.PartialAssignment
noncomputable section
universe u
variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ}

/-- Bit coordinates on the left and incidence coordinates on the right. -/
abbrev SumCoord (I S B : Type u) := ((I ⊕ S) × B) ⊕ (I × S)

abbrev SumVal (h : I → ℕ) (t : S → ℕ) (B : Type u) : SumCoord I S B → Type :=
  SumValue (fun _ : (I ⊕ S) × B => Bool) (fun p : I × S => Entry h t p.1 p.2)

abbrev SumData (h : I → ℕ) (t : S → ℕ) (B : Type u) := PartialAssignment (SumVal h t B)

abbrev splitData (h : I → ℕ) (t : S → ℕ) (B : Type u) :
    SumData h t B ≃o DataPoset h t B :=
  sumEquiv (fun _ : (I ⊕ S) × B => Bool) (fun p : I × S => Entry h t p.1 p.2)

/-- A bit touches one label, an entry touches both of its labels. -/
def endpts (I S B : Type u) : SumCoord I S B → Set (I ⊕ S)
  | .inl (l,_) => {l}
  | .inr (i,s) => {.inl i, .inr s}

@[simp] theorem endpts_inl (l : I ⊕ S) (b : B) :
    endpts I S B (.inl (l,b)) = {l} := rfl

@[simp] theorem endpts_inr (B : Type u) (i : I) (s : S) :
    endpts I S B (.inr (i,s)) = {.inl i, .inr s} := rfl

theorem endpts_countable (x : SumCoord I S B) : (endpts I S B x).Countable := by
  rcases x with ⟨l,b⟩|⟨i,s⟩ <;> simp

namespace Motion

/-- The conjugate order action on a single partial assignment. -/
def sumAction (h : I → ℕ) (t : S → ℕ) (B : Type u) :
    Motion h t →* (SumData h t B ≃o SumData h t B) where
  toFun g := ((splitData h t B).trans (dataAction h t B g)).trans (splitData h t B).symm
  map_one' := by
    rw [map_one]
    apply OrderIso.ext; funext p
    exact (splitData h t B).symm_apply_apply _
  map_mul' g k := by
    rw [map_mul]
    apply OrderIso.ext; funext p
    let e := splitData h t B
    change e.symm (dataAction h t B g (dataAction h t B k (e p))) =
      e.symm (dataAction h t B g (e (e.symm (dataAction h t B k (e p)))))
    rw [OrderIso.apply_symm_apply]

@[simp] theorem splitData_sumAction (g : Motion h t) (p : SumData h t B) :
    splitData h t B (sumAction h t B g p) = dataAction h t B g (splitData h t B p) :=
  (splitData h t B).apply_symm_apply _

theorem sumAction_bit (g : Motion h t) (p : SumData h t B) (l : I ⊕ S) (b : B) :
    (sumAction h t B g p).val (.inl (g.labels l,b)) = p.val (.inl (l,b)) :=
  g.bitsAction_apply (splitData h t B p).1 l b

theorem sumAction_entry (g : Motion h t) (p : SumData h t B) (i : I) (s : S) :
    (sumAction h t B g p).val (.inr (g.permI i, g.permS s)) =
      (p.val (.inr (i,s))).map (fun x =>
        change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) x +
          reduce _ _ (g.rot (g.permI i))) :=
  g.tableAction_apply (splitData h t B p).2 i s

variable [PartialOrder D]

def sumProductAction (B : Type u) (d : Motion h t →* (D ≃o D)) :
    Motion h t →* (SumData h t B × D ≃o SumData h t B × D) :=
  combine (sumAction h t B) d

@[simp] theorem sumProductAction_apply (d : Motion h t →* (D ≃o D))
    (g : Motion h t) (p : SumData h t B × D) :
    sumProductAction B d g p = (sumAction h t B g p.1, d g p.2) := rfl

end Motion
end
end Halving.Support
