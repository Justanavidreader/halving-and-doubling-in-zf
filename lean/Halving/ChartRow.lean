/- Paper reference: Halving-and-doubling.latex, §5.2, §6 (5), and §7, Lemma 7.
The least levels and the fixed reference library give a row at any minimum scope. -/

import Halving.DiagramsDensity
import Halving.DiagramsPrefix
import Halving.LocalityConcrete
import Halving.CodesRow

open scoped Cardinal

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.Codes

namespace Halving.Diagrams.Levels.Step

noncomputable section

universe u

variable {I S : Type u} {h : I → ℕ} {t : S → ℕ} {C : Levels.{u}}
  {e : ∀ k, C.Hom (k + 1) k} (z : Step h t e) {L : Set I}

/-- Rotation exceptions on the weaker member of the step remain inside the base. -/
theorem exceptions_subset (hL : L ⊆ indices (C.labels z.p)) :
    L ⊆ indices (C.labels z.q) :=
  fun _ hi => z.labels_subset (hL hi)

abbrev rowLayout (hL : L ⊆ indices (C.labels z.p)) :=
  coneLayout z.q z.qI_ne z.qS_ne (z.exceptions_subset hL)

abbrev indexLevel (r : Set.Iic z.q) :=
  (diagrams z.q z.qI_ne z.qS_ne r).1.level

abbrev markerLevel (r : Set.Iic z.q) :=
  (diagrams z.q z.qI_ne z.qS_ne r).2.level

theorem indexLevel_anti : Antitone z.indexLevel :=
  fun r s hrs => Diagram.level_anti ((diagrams_le z.q z.qI_ne z.qS_ne r s).mp hrs).1

theorem markerLevel_anti : Antitone z.markerLevel :=
  fun r s hrs => Diagram.level_anti ((diagrams_le z.q z.qI_ne z.qS_ne r s).mp hrs).2

theorem indexRoot_level (hL : L ⊆ indices (C.labels z.p)) (r : Set.Iic z.q) :
    h ((z.rowLayout hL).root r).1 = z.indexLevel r :=
  (diagrams z.q z.qI_ne z.qS_ne r).1.root_level

theorem markerRoot_level (hL : L ⊆ indices (C.labels z.p)) (r : Set.Iic z.q) :
    t ((z.rowLayout hL).root r).2 = z.markerLevel r :=
  (diagrams z.q z.qI_ne z.qS_ne r).2.root_level

/-- Both levels of the representing diagram are minimal in the ideal. -/
structure IsMinimumScope (J : Set (Set.Iic z.q)) (r : Set.Iic z.q) : Prop where
  mem : r ∈ J
  le : ∀ s ∈ J, z.indexLevel r ≤ z.indexLevel s ∧ z.markerLevel r ≤ z.markerLevel s

theorem IsMinimumScope.levels_above {z : Step h t e} {J : Set (Set.Iic z.q)} {r s : Set.Iic z.q}
    (hr : z.IsMinimumScope J r) (hs : s ∈ J) (hrs : r ≤ s) :
    z.indexLevel s = z.indexLevel r ∧ z.markerLevel s = z.markerLevel r :=
  ⟨le_antisymm (z.indexLevel_anti hrs) (hr.le s hs).1,
   le_antisymm (z.markerLevel_anti hrs) (hr.le s hs).2⟩

/-- Minimizing the sum in a directed ideal minimizes both levels separately. -/
theorem exists_minimumScope (J : Order.Ideal (Set.Iic z.q)) :
    ∃ r, z.IsMinimumScope (J : Set _) r := by
  obtain ⟨r, hr, least⟩ := CofinalChain.minimum J.nonempty z.indexLevel z.markerLevel
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨d, hd, hrd, hsd⟩ := J.directed r hr s hs
  obtain ⟨hi, hm⟩ := CofinalChain.constant_above z.indexLevel_anti z.markerLevel_anti least hd hrd
  rw [← hi, ← hm]
  exact ⟨z.indexLevel_anti hsd, z.markerLevel_anti hsd⟩

theorem top_minimumScope : z.IsMinimumScope Set.univ ⊤ :=
  ⟨Set.mem_univ _, fun _ _ => ⟨z.indexLevel_anti le_top, z.markerLevel_anti le_top⟩⟩

@[simp] theorem indexLevel_top : z.indexLevel ⊤ = z.n + 1 := rfl

@[simp] theorem markerLevel_top : z.markerLevel ⊤ = z.n + 1 := rfl

theorem IsMinimumScope.countable_above {z : Step h t e} (bound : C.LoopBound)
    {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q} (hr : z.IsMinimumScope (J : Set _) r) :
    {s | s ∈ (J : Set _) ∧ r ≤ s}.Countable :=
  countable_section_of_bound z.q z.qI_ne z.qS_ne bound J.directed r
    (fun _ hs hrs => hr.levels_above hs hrs)

section Templates

variable (hL : L ⊆ indices (C.labels z.p)) (bound : C.LoopBound)

include bound in
theorem rowPool_nonempty (J : Order.Ideal (Set.Iic z.q)) :
    ((z.rowLayout hL).pool (J : Set _)).Nonempty := by
  apply Layout.pool_nonempty_of_levels _ J.nonempty J.directed z.indexLevel z.indexLevel_anti
  intro r _ same
  apply countable_section_of_bound z.q z.qI_ne z.qS_ne bound J.directed r
  intro s hs hrs
  obtain ⟨hi, hm⟩ := same s hs hrs
  exact ⟨hi, by simpa only [z.markerRoot_level hL] using hm⟩

variable (b : Library (z.rowLayout hL))

include bound in
theorem selected_markerLevel {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q}
    (hr : z.IsMinimumScope (J : Set _) r) :
    (b.selected (J : Set _)).1 = z.markerLevel r := by
  have least := b.least_marker (z.rowPool_nonempty hL bound J)
  refine le_antisymm (least.2 ⟨r, hr.mem, z.markerRoot_level hL r⟩) ?_
  obtain ⟨s, hs, he⟩ := least.1
  exact (hr.le s hs).2.trans_eq ((z.markerRoot_level hL s).symm.trans he)

include bound in
theorem selected_markerLevel_univ (J : Order.Ideal (Set.Iic z.q))
    (hJ : (J : Set (Set.Iic z.q)) = Set.univ) :
    (b.selected (J : Set _)).1 = z.n + 1 := by
  have hr : z.IsMinimumScope (J : Set _) ⊤ := hJ.symm ▸ z.top_minimumScope
  exact (z.selected_markerLevel hL bound b hr).trans z.markerLevel_top

/-- Relabelling an ideal preserves its selected reference chain and marker level. -/
theorem row_template_move {J J' : Order.Ideal (Set.Iic z.q)}
    (k : (z.rowLayout hL).Place (J : Set _) (J' : Set _)) :
    b.selected (J : Set _) = b.selected (J' : Set _) :=
  b.selected_eq k

end Templates

variable (B : Type u) (sm : C.SmallArrows 𝔠) (mergers : C.HasMergers)
  (hi : Supplies h) (hs : Supplies t)

local notation "F" => C.localGeometry B sm mergers hi hs

variable {X : (system (Motion.sumProductAction B (C.onD h t))).Name}

theorem row_localInput_p (hL : L ⊆ indices (C.labels z.p))
    (hfix : ∀ g ∈ fixOn h t (C.labels z.p) L, g • X = X) : (F).Local z.p X := by
  intro g hg
  have fixed := mem_Fix.mp
    (show g ∈ Fix h t (C.labels z.p) from hg)
  exact hfix g ((mem_fixOn hL).mpr ⟨fixed.1, fun i hi => fixed.2 i (hL hi)⟩)

theorem row_localInput (hL : L ⊆ indices (C.labels z.p))
    (hfix : ∀ g ∈ fixOn h t (C.labels z.p) L, g • X = X) : (F).Local z.q X :=
  (F).local_mono z.le (z.row_localInput_p B sm mergers hi hs hL hfix)

/-- Read the selected row at an identified marker level. This equality
allows comparison in a common code type under transport. -/
def rowAtLevel (joins : C.HasJoins) (hL : L ⊆ indices (C.labels z.p))
    (hfix : ∀ g ∈ fixOn h t (C.labels z.p) L, g • X = X)
    (bound : C.LoopBound) (b : Library (z.rowLayout hL))
    {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q}
    (hr : z.IsMinimumScope (J : Set _) r) {m : ℕ}
    (hm : (b.selected (J : Set _)).1 = m) : Row F (z.rowLayout hL) m where
  input := X
  rank := nameRank X.raw
  local_input := z.row_localInput B sm mergers hi hs hL hfix
  cone := C.localGeometry_cone B sm mergers hi hs joins z.q
  ref := hm ▸ (b.selected (J : Set _)).2
  J := J
  place := by
    subst m
    exact b.anchor (z.rowPool_nonempty hL bound J)
  scope := r
  low := ((z.markerRoot_level hL r).trans
    ((z.selected_markerLevel hL bound b hr).symm.trans hm)).le
  facts p := C.coneLocalFacts B sm mergers hi hs joins (principal p)
    (z.row_localInput B sm mergers hi hs hL hfix) z.qI_ne z.qS_ne (z.exceptions_subset hL)
    (fun a ha => hfix _ ((mem_fixOn hL).mpr ⟨by simp, fun i hi => ha i (by simpa using hi)⟩)) m

/-- The local name system, reference and rotation data at one minimum scope.
The anchor placement may depend on the ideal. The template is fixed
throughout its orbit. -/
def row (joins : C.HasJoins) (hL : L ⊆ indices (C.labels z.p))
    (hfix : ∀ g ∈ fixOn h t (C.labels z.p) L, g • X = X)
    (bound : C.LoopBound) (b : Library (z.rowLayout hL))
    {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q}
    (hr : z.IsMinimumScope (J : Set _) r) :
    Row F (z.rowLayout hL) (b.selected (J : Set _)).1 :=
  z.rowAtLevel B sm mergers hi hs joins hL hfix bound b hr rfl

end

end Halving.Diagrams.Levels.Step
