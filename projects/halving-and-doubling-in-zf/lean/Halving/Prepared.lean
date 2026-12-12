/- Paper reference: Halving-and-doubling.latex, §5 (1), §§6.3 and 7.
A step is chosen densely with the given name supported on its smaller
diagram. One fixed reference library works over all ideals above it. -/

import Halving.Model
import Halving.ChartRow
import Halving.ConditionEnlarge
import Halving.ConditionAssemblyCodes

namespace Halving.Model

open OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles.Example Halving.Diagrams.Levels
open Halving.Locality Halving.Support Halving.Codes Halving.Forcing
open scoped Cardinal
noncomputable section

abbrev Data := SumData level level Bit

theorem bit_large : Uncountable Bit := by
  constructor
  intro hc
  have hb := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_out] at hb
  exact Cardinal.aleph0_lt_aleph_one.not_ge hb

namespace Diagrams

variable (A : Diagrams)
abbrev D := A.C.Pair level level

def drop (n : ℕ) := Classical.choice (A.laws.drops n)

/-- The support of the input is already contained in the p-diagrams.
The larger q-diagrams support the graph. -/
structure Prepared (X : A.model.Name) where
  z : Step level level A.drop
  L : Set Label
  count : L.Countable
  pins : L ⊆ indices (A.C.labels z.p)
  fixed : ∀ g ∈ fixOn level level (A.C.labels z.p) L, g • X = X

theorem prepare (X : A.model.Name) (r : A.D) : ∃ U : A.Prepared X, U.z.q ≤ r := by
  obtain ⟨J,L,hJ,hf⟩ := name_support A.action X
  obtain ⟨z,hz,sub⟩ := step_dense A.small A.many A.laws.merges
    pools pools A.drop J hJ.small hJ.bounded r
  have hL : L ⊆ indices (A.C.labels z.p) := fun _ hi => sub (hJ.subset hi)
  refine ⟨⟨z,L,hJ.countable,hL,?_⟩,z.le.trans hz⟩
  intro g hg
  obtain ⟨hl,hr⟩ := (mem_fixOn hL).mp hg
  exact hf g ((mem_fixOn hJ.subset).mpr ⟨fun l h => hl l (sub h),hr⟩)

namespace Prepared

variable {A} {X : A.model.Name} (U : A.Prepared X)

abbrev base := U.z.q
abbrev ideal := Order.Ideal (Set.Iic U.base)
abbrev support := fixOn level level (A.C.labels U.base) U.L

theorem small : U.support ∈ A.model.filter :=
  ⟨A.C.labels U.base,U.L,⟨A.C.labels_small A.small U.base,A.C.labels_bounded U.base,
    U.count,U.z.exceptions_subset U.pins⟩,le_rfl⟩

theorem fixed_base (g) (hg : g ∈ U.support) : A.geometry.onD g U.base = U.base :=
  A.C.fixedD U.base g hg.1

theorem fixed_input (g) (hg : g ∈ U.support) : g • X = X :=
  U.fixed g ⟨fun _ h => hg.1 _ (U.z.labels_subset h),hg.2⟩

theorem fixed_spin (g : Rotation level) (hg : On U.Lᶜ g) :
    Motion.spin level g • X = X :=
  U.fixed _ ((mem_fixOn U.pins).mpr ⟨by simp,fun i hi => hg i (by simpa using hi)⟩)

theorem local_old : A.geometry.Local U.z.p X :=
  U.z.row_localInput_p Bit A.small A.laws.merges pools pools U.pins U.fixed

theorem local_input : A.geometry.Local U.base X :=
  A.geometry.local_mono U.z.le U.local_old

theorem cone : A.geometry.InCone U.base :=
  A.C.localGeometry_cone Bit A.small A.laws.merges pools pools A.laws.joins U.base

theorem chains : HasCofinalChains (Set.Iic U.base) := by
  intro J hne _ hdir
  obtain ⟨c,_⟩ := CofinalChain.of_levels hne hdir U.z.indexLevel_anti U.z.markerLevel_anti
    (fun r _ same => countable_section_of_bound U.z.q U.z.qI_ne U.z.qS_ne
       A.laws.thin.loopBound hdir r same)
  exact ⟨c⟩

abbrev layout := U.z.rowLayout U.pins

def library : Library U.layout := Classical.choice (Library.exists_library _)

def minimumScope (J : U.ideal) := Classical.choose (U.z.exists_minimumScope J)

theorem minimum (J : U.ideal) : U.z.IsMinimumScope (J : Set (Set.Iic U.base)) (U.minimumScope J) :=
  Classical.choose_spec (U.z.exists_minimumScope J)

/-- All stabilizer classes on one ideal have the same domain of codes. -/
abbrev m (J : U.ideal) := (U.library.selected (J : Set (Set.Iic U.base))).1

abbrev row (J : U.ideal) : Row A.geometry U.layout (U.m J) :=
  U.z.row Bit A.small A.laws.merges pools pools A.laws.joins U.pins U.fixed
    A.laws.thin.loopBound U.library (U.minimum J)

theorem root_zero (J : U.ideal) (full : (J : Set (Set.Iic U.base)) = Set.univ) (g : (U.row J).K) :
    g = 0 := by
  apply rotationGroup_trivial _ g
  intro i hi
  have top : (⊤ : Set.Iic U.base) ∈ (J : Set (Set.Iic U.base)) := by rw [full]; trivial
  have he : i ∈ indices (A.C.labels U.base) := (U.layout.core_subset top hi).1
  have low := U.z.qI.bound i ((A.C.inl_mem_labels U.base i).mp he)
  exact low.trans_eq (U.z.selected_markerLevel_univ U.pins A.laws.thin.loopBound U.library J full).symm

abbrev domain (J : U.ideal) := Code level (U.m J) A.model.Name

def bits : Cut ↪ Bit :=
  let _ := bit_large
  Classical.choice (bit_index Bit)

abbrev chart (J : U.ideal) : ConditionChart A.geometry U.base X J :=
  (U.row J).conditionChart bits WellOrderingRel WellOrderingRel J rfl (U.minimum J).mem rfl

theorem covers_top {p : Data} (rich : A.geometry.Rich X p U.base) (J : U.ideal)
    (full : (J : Set (Set.Iic U.base)) = Set.univ) : (U.chart J).Covers p := by
  apply (U.row J).conditionChart_covers bits WellOrderingRel WellOrderingRel J rfl
    (U.minimum J).mem rfl
  intro q hq x H _
  exact (U.row J).good_at_root bits WellOrderingRel full (U.root_zero J full) rfl rich hq H

end Prepared
end Diagrams
end
end Halving.Model
