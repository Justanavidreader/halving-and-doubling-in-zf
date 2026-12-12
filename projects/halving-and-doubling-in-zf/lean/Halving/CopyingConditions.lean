/- Paper reference: Halving-and-doubling.latex, §3.
Countable partial assignments and disjoint supports give independent hits. -/

import Mathlib.Data.Set.Countable
import Mathlib.Order.Ideal

/-!
# Countable assignments and independent hits

The forcing order is reverse extension. Entries may have different types,
so a single condition can specify bits and entries in varying finite groups.
The density proof uses only countability and disjointness away from the root.
-/

namespace Halving

universe u v w

/-- A countable partial section of a family of types. -/
structure PartialAssignment {ι : Type u} (Val : ι → Type v) where
  val : ∀ i, Option (Val i)
  countable_dom : Set.Countable {i | val i ≠ none}

namespace PartialAssignment

variable {ι : Type u} {Val : ι → Type v}

def dom (p : PartialAssignment Val) : Set ι := {i | p.val i ≠ none}

@[simp] theorem mem_dom (p : PartialAssignment Val) (i : ι) :
    i ∈ p.dom ↔ p.val i ≠ none := Iff.rfl

@[ext] theorem ext {p q : PartialAssignment Val} (h : ∀ i, p.val i = q.val i) : p = q := by
  cases p
  cases q
  congr
  exact funext h

instance : PartialOrder (PartialAssignment Val) where
  le p q := ∀ i b, q.val i = some b → p.val i = some b
  le_refl _ := fun _ _ h ↦ h
  le_trans _ _ _ h₁ h₂ := fun i b h ↦ h₁ i b (h₂ i b h)
  le_antisymm p q h₁ h₂ := by
    apply ext
    intro i
    cases hp : p.val i with
    | some b => exact (h₂ i b hp).symm
    | none =>
      cases hq : q.val i with
      | none => rfl
      | some b => exact (hp.symm.trans (h₁ i b hq))

theorem le_iff (p q : PartialAssignment Val) :
    p ≤ q ↔ ∀ i b, q.val i = some b → p.val i = some b := Iff.rfl

theorem agrees {p q : PartialAssignment Val} (h : p ≤ q) {i : ι} (hi : i ∈ q.dom) :
    p.val i = q.val i := by
  cases e : q.val i with
  | none => exact (hi e).elim
  | some b => exact h i b e

theorem dom_mono {p q : PartialAssignment Val} (h : p ≤ q) : q.dom ⊆ p.dom := by
  intro i hi
  exact fun hn ↦ hi ((agrees h hi).symm.trans hn)

instance : OrderTop (PartialAssignment Val) where
  top := ⟨fun _ ↦ none, by simp⟩
  le_top _ := by
    intro i b h
    cases h

/-- A total assignment extends the partial assignment. -/
def Prescribes (p : PartialAssignment Val) (f : ∀ i, Val i) : Prop :=
  ∀ i b, p.val i = some b → f i = b

theorem Prescribes.weaken {p q : PartialAssignment Val} {f : ∀ i, Val i}
    (hf : p.Prescribes f) (h : p ≤ q) : q.Prescribes f :=
  fun i b e ↦ hf i b (h i b e)

/-- Retain exactly the assignments whose indices belong to the indicated set. -/
noncomputable def restrict (p : PartialAssignment Val) (J : Set ι) : PartialAssignment Val := by
  classical
  refine ⟨fun i ↦ if i ∈ J then p.val i else none, p.countable_dom.mono ?_⟩
  intro i hi
  by_cases h : i ∈ J
  · simpa only [Set.mem_ofPred_eq, ite_eq_left h] using hi
  · exact (hi (ite_eq_right h)).elim

@[simp] theorem restrict_val_of_mem (p : PartialAssignment Val) {J : Set ι} {i : ι}
    (h : i ∈ J) : (p.restrict J).val i = p.val i := by
  simp [restrict, h]

@[simp] theorem restrict_val_of_notMem (p : PartialAssignment Val) {J : Set ι} {i : ι}
    (h : i ∉ J) : (p.restrict J).val i = none := by
  simp [restrict, h]

theorem le_restrict (p : PartialAssignment Val) (J : Set ι) : p ≤ p.restrict J := by
  intro i b h
  by_cases hi : i ∈ J
  · rwa [restrict_val_of_mem p hi] at h
  · rw [restrict_val_of_notMem p hi] at h
    cases h

@[simp] theorem dom_restrict (p : PartialAssignment Val) (J : Set ι) :
    (p.restrict J).dom = p.dom ∩ J := by
  ext i
  by_cases h : i ∈ J <;> simp [h]

theorem le_restrict_iff (p q : PartialAssignment Val) (J : Set ι) :
    p ≤ q.restrict J ↔ ∀ i ∈ J, ∀ b, q.val i = some b → p.val i = some b := by
  constructor
  · intro h i hi b hq
    exact h i b ((q.restrict_val_of_mem hi).trans hq)
  · intro h i b hq
    by_cases hi : i ∈ J
    · exact h i hi b ((q.restrict_val_of_mem hi).symm.trans hq)
    · rw [restrict_val_of_notMem q hi] at hq
      cases hq

section Reindex

variable (e : Equiv.Perm ι) (π : ∀ i, Val (e.symm i) ≃ Val i)

private def coordEquiv : (∀ i, Option (Val i)) ≃ (∀ i, Option (Val i)) :=
  (Equiv.piCongrLeft' (fun i ↦ Option (Val i)) e).trans
    (Equiv.piCongrRight fun i ↦ (π i).optionCongr)

private theorem coordEquiv_apply (f : ∀ i, Option (Val i)) (i : ι) :
    coordEquiv e π f i = (f (e.symm i)).map (π i) :=
  Equiv.optionCongr_apply _ _

/-- Move the coordinates and transport the data in their fibres. -/
def reindex (p : PartialAssignment Val) : PartialAssignment Val where
  val := coordEquiv e π p.val
  countable_dom := by
    apply (p.countable_dom.preimage e.symm.injective).mono
    intro i hi
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, coordEquiv_apply,
      ne_eq, Option.map_eq_none_iff] using hi

@[simp] theorem val_reindex (p : PartialAssignment Val) (i : ι) :
    (p.reindex e π).val i = (p.val (e.symm i)).map (π i) :=
  coordEquiv_apply _ _ _ _

@[simp] theorem dom_reindex (p : PartialAssignment Val) :
    (p.reindex e π).dom = e '' p.dom := by
  ext i
  rw [Set.mem_image_equiv]
  simp

theorem reindex_le_reindex (p q : PartialAssignment Val) :
    p.reindex e π ≤ q.reindex e π ↔ p ≤ q := by
  constructor
  · intro h i b hb
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    have hj := h j (π j b) (by rw [val_reindex, hb]; rfl)
    rw [val_reindex] at hj
    exact Option.map_injective (π j).injective (show
      (p.val (e.symm j)).map (π j) = (some b).map (π j) from hj)
  · intro h i b hb
    rw [val_reindex] at hb ⊢
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [h _ _ ha]
    rfl

theorem reindex_bijective : Function.Bijective (reindex e π) := by
  constructor
  · intro p q hp
    exact ext fun i ↦ congrFun ((coordEquiv e π).injective
      (congrArg PartialAssignment.val hp)) i
  · intro q
    obtain ⟨f, hf⟩ := (coordEquiv e π).surjective q.val
    have hc : Set.Countable {i | f i ≠ none} := by
      apply (q.countable_dom.image e.symm).mono
      intro i hi
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      refine ⟨j, ?_, rfl⟩
      change q.val j ≠ none
      rw [← hf, coordEquiv_apply]
      exact fun h ↦ hi (Option.map_eq_none_iff.mp h)
    exact ⟨⟨f, hc⟩, ext fun i ↦ congrFun hf i⟩

noncomputable def reindexOrderIso : PartialAssignment Val ≃o PartialAssignment Val where
  toEquiv := Equiv.ofBijective _ (reindex_bijective e π)
  map_rel_iff' := reindex_le_reindex e π _ _

@[simp] theorem reindexOrderIso_apply (p : PartialAssignment Val) :
    reindexOrderIso e π p = p.reindex e π := rfl

end Reindex

/-- Two conditions have a joint strengthening. -/
def Compatible (p q : PartialAssignment Val) : Prop := ∃ r, r ≤ p ∧ r ≤ q

theorem compatible_iff (p q : PartialAssignment Val) :
    p.Compatible q ↔ ∀ i ∈ p.dom ∩ q.dom, p.val i = q.val i := by
  constructor
  · rintro ⟨r, hp, hq⟩ i ⟨hi, hj⟩
    exact (agrees hp hi).symm.trans (agrees hq hj)
  · intro he
    classical
    let f : ∀ i, Option (Val i) := fun i ↦ if i ∈ p.dom then p.val i else q.val i
    have hc : Set.Countable {i | f i ≠ none} := by
      apply (p.countable_dom.union q.countable_dom).mono
      intro i hi
      by_cases h : i ∈ p.dom
      · exact Or.inl h
      · exact Or.inr (show q.val i ≠ none from by simpa only [Set.mem_ofPred_eq, f, ite_eq_right h] using hi)
    refine ⟨⟨f, hc⟩, ?_, ?_⟩
    · intro i b hb
      change f i = some b
      have h : i ∈ p.dom := by simp [hb]
      exact (ite_eq_left h).trans hb
    · intro i b hb
      change f i = some b
      by_cases h : i ∈ p.dom
      · exact (ite_eq_left h).trans ((he i ⟨h, by simp [hb]⟩).trans hb)
      · exact (ite_eq_right h).trans hb

/-- Countable closure of the partial-function coordinate of the forcing. -/
theorem countably_closed (p : ℕ → PartialAssignment Val) (hp : Antitone p) :
    ∃ r, ∀ n, r ≤ p n := by
  classical
  let f : ∀ i, Option (Val i) := fun i ↦
    if hi : ∃ n, i ∈ (p n).dom then (p hi.choose).val i else none
  have hc : Set.Countable {i | f i ≠ none} := by
    apply (Set.countable_iUnion fun n ↦ (p n).countable_dom).mono
    intro i hi
    by_cases h : ∃ n, i ∈ (p n).dom
    · exact Set.mem_iUnion.mpr h
    · exact False.elim (hi (by simp only [f, h, ↓reduceDIte]))
  refine ⟨⟨f, hc⟩, ?_⟩
  intro n i b hb
  have h : ∃ n, i ∈ (p n).dom := ⟨n, by simp [hb]⟩
  change f i = some b
  rw [show f i = (p h.choose).val i by simp only [f, h, ↓reduceDIte]]
  have he := agrees (hp (Nat.le_max_right n h.choose)) h.choose_spec
  exact he.symm.trans ((hp (Nat.le_max_left n h.choose)) i b hb)

end PartialAssignment
end Halving
