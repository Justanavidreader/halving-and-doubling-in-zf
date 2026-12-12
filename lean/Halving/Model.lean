/- Paper reference: Halving-and-doubling.latex, §§2–4 and §8.
The diagram and witness are realized in one symmetric system. Separation.lean
constructs the required tests for all infinite names. -/

import Halving.DiagramsCountable
import Halving.LocalityConcrete
import Halving.ConditionAssembly
import Halving.CyclesExample

/-!
# The two-coordinate forcing of Halving-and-doubling.latex, §§2–4 and 7–8

Use the actual category existence theorem, the two labelled diagrams and
the semidirect product. This construction includes an auxiliary level zero,
needed by the uniform diagram definitions. Its singleton cycles do not
affect the obstruction, which uses arbitrarily high positive levels.

The condition-level hypothesis in `consistent_of_tables` isolates the
universal step proved in Separation.lean. The negative theorem uses
only marker geometry, independently of the positive argument.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Diagrams Halving.Diagrams.Levels
open Halving.Cycles.Example Halving.Forcing
open scoped Cardinal

namespace Halving.Model
noncomputable section

abbrev level : Label → ℕ := Prod.fst

theorem pools : Supplies level := by
  intro n
  let f : Pool → {y : Label // level y = n} := fun a => ⟨(n,a),rfl⟩
  have hi : Function.Injective f := fun _ _ e =>
    congrArg (fun i : {y : Label // level y = n} => i.val.2) e
  have he : 𝔠 < #Pool := by rw [Cardinal.mk_out]; exact Order.lt_succ _
  exact he.trans_le (Cardinal.mk_le_of_injective hi)

theorem high (n : ℕ) : ∃ i, n < level i := ⟨(n + 1,marker.2), Nat.lt_succ_self n⟩

theorem markers (i : Label) : ¬ Set.Countable {s | level s = level i} :=
  fun hc => (pools (level i)).not_ge
    ((Cardinal.mk_le_aleph0_iff.mpr hc).trans Cardinal.aleph0_le_continuum)

local instance : Uncountable Bit := by
  constructor
  intro hc
  have hb := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_out] at hb
  exact Cardinal.aleph0_lt_aleph_one.not_ge hb

structure Diagrams where
  C : Levels.{0}
  laws : C.DiagramLaws Schedule.BigStage
  small : C.SmallArrows 𝔠
  many : C.ManyArrows 𝔠

theorem exists_diagrams : Nonempty Diagrams := by
  obtain ⟨C, laws, _, small, exact_card⟩ := diagram_geometry
  exact ⟨C, laws, small, fun hk => (exact_card hk).ge⟩

namespace Diagrams
variable (A : Diagrams)

abbrev Conditions := SumData level level Bit × A.C.Pair level level
abbrev action := Motion.sumProductAction Bit (A.C.onD level level)
abbrev model := system A.action
abbrev geometry := A.C.localGeometry Bit A.small A.laws.merges pools pools
def markerGeometry : MarkerGeometry (A.C.onD level level) :=
  Levels.markerGeometry level A.small A.many A.laws.merges pools

theorem forces_ZF (p : A.Conditions) :
    ∀ φ ∈ SetLanguage.ZF, A.model.Forces Fin.elim0 p φ := A.model.forces_ZF p

theorem forces_not_doubling : A.model.Forces Fin.elim0 ⊤ universalDoubling.neg :=
  A.markerGeometry.forces_neg Bit (fun s => pools (level s)) high markers

/-- The local existence statement concerns only the local tests on
representatives and their density, before converting them to an HS graph. -/
def CoveredTables (p : A.Conditions) : Prop :=
  ∀ (X : A.model.Name) (q : A.Conditions), q ≤ p → A.model.Forces ![X] q infiniteSet →
    ∃ r, r ≤ q ∧ ∃ T : ConditionTables A.geometry r.2 X, T.Covers r.1

theorem consistent_of_tables {p : A.Conditions} (tables : A.CoveredTables p) :
    Consistent separationTheory := by
  have ht : HasConditionTables A.geometry p :=
    ⟨A.C.localGeometry_dense Bit A.small A.laws.merges pools pools A.many, tables⟩
  exact A.markerGeometry.consistent_of_local_edges Bit (fun s => pools (level s))
    high markers (hasLocalEdges_of_conditionTables ht)

end Diagrams

theorem product_with_negative :
    ∃ A : Diagrams, (∀ φ ∈ SetLanguage.ZF, A.model.Forces Fin.elim0 ⊤ φ) ∧
      A.model.Forces Fin.elim0 ⊤ universalDoubling.neg := by
  obtain ⟨A⟩ := exists_diagrams
  exact ⟨A,A.forces_ZF ⊤,A.forces_not_doubling⟩

end
end Halving.Model
