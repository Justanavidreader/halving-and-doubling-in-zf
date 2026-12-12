/- Paper reference: Halving-and-doubling.latex, §3.
A filter can be pasted with a ground witness while retaining its restricted tests. -/

import Halving.LocalityTrace

/-!
# Pasting a first-coordinate filter

For a single ground witness d and a moved occurrence of its restriction,
use the new filter on the specified coordinates and d off them. This
produces a filter through the original d without changing any of the
restricted tests, including a simultaneous family of negative tests.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type}

section Paste

variable (J : Set ι) (d : Data Val)

/-- Use a on J and d elsewhere. -/
def paste (a : Data Val) : Data Val := by
  classical
  refine ⟨fun i => if i ∈ J then a.val i else d.val i, ?_⟩
  apply (a.countable_dom.union d.countable_dom).mono
  intro i hi
  by_cases h : i ∈ J
  · exact Or.inl (by simpa only [Set.mem_ofPred_eq,ite_eq_left h] using hi)
  · exact Or.inr (by simpa only [Set.mem_ofPred_eq,ite_eq_right h] using hi)

theorem paste_mono : Monotone (paste J d) := by
  intro a b h i x hx
  by_cases hi : i ∈ J
  · simp only [paste,ite_eq_left hi] at hx ⊢
    exact h _ _ hx
  · simpa only [paste,ite_eq_right hi] using hx

theorem paste_le {a : Data Val} (ha : a ≤ d.restrict J) : paste J d a ≤ d := by
  intro i x hx
  by_cases hi : i ∈ J
  · simp only [paste,ite_eq_left hi]
    exact ha i x ((d.restrict_val_of_mem hi).trans hx)
  · simpa only [paste,ite_eq_right hi] using hx

theorem paste_restrict (a e : Data Val) :
    paste J d a ≤ e.restrict J ↔ a ≤ e.restrict J := by
  rw [PartialAssignment.le_restrict_iff,PartialAssignment.le_restrict_iff]
  constructor <;> intro h i hi b hb <;>
    simpa only [paste,ite_eq_left hi] using h i hi b hb

/-- Pull back the new filter by e, restrict to J, then use d outside J. -/
def pasted (e : Data Val ≃o Data Val) (F : GenericFilter (Data Val)) :
    GenericFilter (Data Val) where
  carrier := {p | ∃ a : Data Val, e a ∈ F ∧ paste J d a ≤ OrderDual.ofDual p}
  lower' := by
    rintro p q hp ⟨a,ha,hqa⟩
    exact ⟨a,ha,hqa.trans hp⟩
  nonempty' := by
    obtain ⟨x,hx⟩ := F.nonempty
    exact ⟨_,e.symm (OrderDual.ofDual x),by rwa [e.apply_symm_apply],le_rfl⟩
  directed' := by
    rintro p ⟨a,ha,hpa⟩ q ⟨b,hb,hqb⟩
    obtain ⟨z,hz,hza,hzb⟩ := F.directed _ ha _ hb
    let c := e.symm (OrderDual.ofDual z)
    have hc : e c = OrderDual.ofDual z := e.apply_symm_apply _
    exact ⟨OrderDual.toDual (paste J d c),⟨c,hc.symm ▸ hz,le_rfl⟩,
      (paste_mono J d (e.le_iff_le.mp (hc.trans_le hza))).trans hpa,
      (paste_mono J d (e.le_iff_le.mp (hc.trans_le hzb))).trans hqb⟩

theorem pasted_iff (e : Data Val ≃o Data Val) (F : GenericFilter (Data Val)) (b : Data Val) :
    b.restrict J ∈ pasted J d e F ↔ e (b.restrict J) ∈ F := by
  constructor
  · rintro ⟨a,ha,hba⟩
    exact F.lower (e.monotone ((paste_restrict J d a b).mp hba)) ha
  · intro h
    exact ⟨b.restrict J,h,(paste_restrict J d _ b).mpr le_rfl⟩

end Paste

variable [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

namespace Geometry

variable (G : Geometry S L) {F' : GenericFilter (Data Val)} {g : Γ} {s : D} {d : Data Val}

/-- Transferring a restricted trigger is enough to find a source
presentation containing the entire witness and with the prescribed
trace. No genericity of this auxiliary filter is claimed or needed. -/
theorem transfer_witness (hd : G.onR g (G.restrict d s) ∈ F') :
    ∃ F : GenericFilter (Data Val), d ∈ F ∧ G.PreservesTrace F F' s g := by
  let J := {i | G.endpts i ⊆ G.labels s}
  exact ⟨pasted J d (G.onR g) F',⟨d.restrict J,hd,paste_le J d le_rfl⟩,
    fun a => pasted_iff J d _ _ a⟩

end Geometry

end

end Halving.Locality
