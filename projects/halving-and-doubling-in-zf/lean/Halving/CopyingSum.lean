/- Paper reference: Halving-and-doubling.latex, §3.
Bit assignments and incidence assignments combine as a disjoint sum. -/

import Halving.CopyingConditions

/-!
# Combining the two kinds of assignments

The bit coordinates and the index-marker entries are disjoint types.
Combining and separating the assignments respects the forcing order,
cuts and coordinate changes.
-/

namespace Halving.PartialAssignment

universe u v w

variable {I : Type u} {J : Type v} (U : I → Type w) (V : J → Type w)

/-- The dependent assignment type on both sorts of coordinates. -/
abbrev SumValue : I ⊕ J → Type w := Sum.elim U V

private def split (r : PartialAssignment (SumValue U V)) :
    PartialAssignment U × PartialAssignment V :=
  (⟨fun i ↦ r.val (.inl i), r.countable_dom.preimage Sum.inl_injective⟩,
   ⟨fun j ↦ r.val (.inr j), r.countable_dom.preimage Sum.inr_injective⟩)

private def combine (p : PartialAssignment U × PartialAssignment V) :
    PartialAssignment (SumValue U V) where
  val := fun i ↦ match i with
    | .inl a => p.1.val a
    | .inr b => p.2.val b
  countable_dom := by
    apply ((p.1.countable_dom.image (Sum.inl : I → I ⊕ J)).union
      (p.2.countable_dom.image Sum.inr)).mono
    rintro (i|j) h
    · exact Or.inl ⟨i,h,rfl⟩
    · exact Or.inr ⟨j,h,rfl⟩

/-- Split a single assignment into the independent factors. -/
def sumEquiv : PartialAssignment (SumValue U V) ≃o
    PartialAssignment U × PartialAssignment V where
  toFun := split U V
  invFun := combine U V
  left_inv r := by
    apply ext
    rintro (i|j) <;> rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨hp,hq⟩ (i|j)
      · exact hp i
      · exact hq j
    · intro h
      exact ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩

@[simp] theorem inl_val (r : PartialAssignment (SumValue U V)) (i : I) :
    (sumEquiv U V r).1.val i = r.val (.inl i) := rfl

@[simp] theorem inr_val (r : PartialAssignment (SumValue U V)) (j : J) :
    (sumEquiv U V r).2.val j = r.val (.inr j) := rfl

@[simp] theorem symm_inl_val (p : PartialAssignment U × PartialAssignment V) (i : I) :
    ((sumEquiv U V).symm p).val (.inl i) = p.1.val i := rfl

@[simp] theorem symm_inr_val (p : PartialAssignment U × PartialAssignment V) (j : J) :
    ((sumEquiv U V).symm p).val (.inr j) = p.2.val j := rfl

theorem sumEquiv_restrict (r : PartialAssignment (SumValue U V)) (R : Set (I ⊕ J)) :
    sumEquiv U V (r.restrict R) =
      ((sumEquiv U V r).1.restrict (Sum.inl ⁻¹' R),
       (sumEquiv U V r).2.restrict (Sum.inr ⁻¹' R)) := by
  apply Prod.ext
  · apply ext
    intro i
    by_cases hi : Sum.inl i ∈ R <;> simp [restrict, hi]
    rfl
  · apply ext
    intro j
    by_cases hj : Sum.inr j ∈ R <;> simp [restrict, hj]
    rfl


section Reindex
variable (e : Equiv.Perm I) (f : Equiv.Perm J)
    (a : ∀ i, U (e.symm i) ≃ U i) (b : ∀ j, V (f.symm j) ≃ V j)

/-- Combine the fibre equivalences in two coordinate changes. -/
def sumTransport : ∀ k, SumValue U V ((Equiv.sumCongr e f).symm k) ≃ SumValue U V k
  | .inl i => a i
  | .inr j => b j

theorem sumEquiv_reindex (r : PartialAssignment (SumValue U V)) :
    sumEquiv U V (r.reindex (Equiv.sumCongr e f) (sumTransport U V e f a b)) =
      ((sumEquiv U V r).1.reindex e a, (sumEquiv U V r).2.reindex f b) := by
  apply Prod.ext
  · exact ext fun _ ↦ rfl
  · exact ext fun _ ↦ rfl

theorem sumEquiv_reindexOrderIso (r : PartialAssignment (SumValue U V)) :
    sumEquiv U V (reindexOrderIso (Equiv.sumCongr e f) (sumTransport U V e f a b) r) =
      (OrderIso.prodCongr (reindexOrderIso e a) (reindexOrderIso f b)) (sumEquiv U V r) :=
  sumEquiv_reindex U V e f a b r

theorem symm_reindexOrderIso (p : PartialAssignment U × PartialAssignment V) :
    (sumEquiv U V).symm
      (OrderIso.prodCongr (reindexOrderIso e a) (reindexOrderIso f b) p) =
     reindexOrderIso (Equiv.sumCongr e f) (sumTransport U V e f a b)
        ((sumEquiv U V).symm p) := by
  apply (sumEquiv U V).injective
  rw [sumEquiv_reindexOrderIso, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

end Reindex
end Halving.PartialAssignment
