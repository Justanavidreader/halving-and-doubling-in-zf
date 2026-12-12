/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Slot and command fields admit a common cardinal bound. -/

import Halving.DiagramsCodes
import Halving.DiagramsSchedule

/-!
# Cardinal bounds for slots and commands

All command fields, including the double table of overlap specifications,
fit into a single scheduling index. Empty or extraneous entries are allowed
when coding requests, since only well-formed requests need execution.
-/

namespace Halving.Diagrams.Schedule

open Cardinal

variable {I : Type} [LinearOrder I] (S : Schedule I)

include S in
theorem card : #I = 𝔠 := by
  rw [mk_congr S.codes]
  simp only [mk_arrow, lift_id, mk_nat, aleph0_power_aleph0]

include S in
theorem slot_card : #(Slot I) = 𝔠 := by
  simp only [Slot, mk_prod, lift_id, mk_option, S.card, mk_arrow, mk_nat, aleph0_power_aleph0,
    add_one_of_aleph0_le aleph0_le_continuum, mul_eq_self aleph0_le_continuum]

noncomputable def slotEquiv : Slot I ≃ I :=
  (Cardinal.eq.mp (S.slot_card.trans S.card.symm)).some

noncomputable def slot : Slot I ↪ I := S.slotEquiv.toEmbedding

/-- Coordinates of a command, unpacked for cardinal arithmetic. -/
def unbundle (I : Type) : Command I ≃ Bool × ℕ × ℕ × Slot I × Slot I ×
    (ℕ → Slot I) × (ℕ → ℕ) × (ℕ → ℕ → Option (ℕ × Slot I × Slot I)) where
  toFun c := (c.insert, c.h, c.k, c.a, c.e, c.n, c.q, c.marks)
  invFun := fun ⟨b, h, k, a, e, n, q, m⟩ => ⟨b, h, k, a, e, n, q, m⟩
  left_inv _ := rfl
  right_inv _ := rfl

include S in
theorem command_card : #(Command I) = 𝔠 := by
  have nt : ℵ₀ * Cardinal.continuum.{0} = 𝔠 := mul_eq_right aleph0_le_continuum aleph0_le_continuum aleph0_ne_zero
  have bt : 2 * Cardinal.continuum.{0} = 𝔠 := mul_eq_right aleph0_le_continuum
    ((show 2 ≤ ℵ₀ by simp).trans aleph0_le_continuum) (by simp)
  rw [mk_congr (unbundle I)]
  simp only [S.slot_card, mk_prod, mk_arrow, lift_id, mk_nat, mk_bool, mk_option,
    add_one_of_aleph0_le aleph0_le_continuum, mul_eq_self aleph0_le_continuum, nt, bt,
    aleph0_power_aleph0, continuum_power_aleph0]

noncomputable def commandEquiv : Command I ≃ I :=
  (Cardinal.eq.mp (S.command_card.trans S.card.symm)).some

noncomputable def command : Command I ↪ I := S.commandEquiv.toEmbedding

/-- Resolve the request at a given step. -/
noncomputable def request (i : I) : Command I := S.commandEquiv.symm (S.atStage i).2

theorem request_repeats (i : I) (c : Command I) :
    ∃ g : I ↪ I, ∀ j, i < g j ∧ (S.atStage (g j)).1 = i ∧ S.request (g j) = c := by
  obtain ⟨g, hg⟩ := S.repeats i (S.commandEquiv c)
  refine ⟨g, fun j => ⟨(hg j).1, ?_, ?_⟩⟩
  · rw [(hg j).2]
  · rw [request, (hg j).2]
    exact S.commandEquiv.symm_apply_apply _

end Halving.Diagrams.Schedule
