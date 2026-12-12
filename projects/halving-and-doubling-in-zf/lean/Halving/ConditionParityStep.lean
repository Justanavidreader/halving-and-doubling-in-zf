/- Paper reference: Halving-and-doubling.latex, §6.2, Lemma 6.
Replacing only the marker coordinate gives the larger rotation action. -/

import Halving.ConditionParityOld
import Halving.LocalityConcrete
import Halving.DiagramsDensity
import Halving.CopyCert
import Halving.ConditionEdges

open scoped Cardinal

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Codes Halving.Locality Halving.Locality.Geometry

namespace Halving.Diagrams.Levels.Step

noncomputable section
universe u

variable {I S : Type u} {h : I → ℕ} {t : S → ℕ} {C : Levels.{u}}
  {e : ∀ k, C.Hom (k+1) k} (z : Step h t e)

/-- Keep the index diagram and restore the previous marker diagram. -/
def markerCut (u : Set.Iic z.q) : C.Pair h t := (u.val.1, z.p.2)

/-- Keep the index diagram and restore the marker diagram of the next root. -/
def nextMarker (u : Set.Iic z.q) : Set.Iic z.q :=
  ⟨(u.val.1, z.q.2), u.property.1, le_rfl⟩

theorem markerCut_le_previous (u : Set.Iic z.q) : z.markerCut u ≤ z.p :=
  ⟨u.property.1.trans z.le.1, le_rfl⟩

theorem le_nextMarker (u : Set.Iic z.q) : u ≤ z.nextMarker u :=
  ⟨le_rfl, u.property.2⟩

theorem nextMarker_le_cut (u : Set.Iic z.q) : (z.nextMarker u).val ≤ z.markerCut u :=
  ⟨le_rfl, z.le.2⟩

theorem markerCut_meets {u v : Set.Iic z.q} (h : u ≤ v) :
    Meets C.labels (z.markerCut v) v.val (z.markerCut u) := by
  constructor
  · exact ⟨le_rfl, v.property.2.trans z.le.2⟩
  · exact ⟨h.1, le_rfl⟩
  · intro label hl
    cases label with
    | inl i => exact (C.inl_mem_labels (z.markerCut v) i).mpr ((C.inl_mem_labels v.val i).mp hl.1)
    | inr s => exact (C.inr_mem_labels (z.markerCut v) s).mpr ((C.inr_mem_labels (z.markerCut u) s).mp hl.2)

variable {L : Set I} (hl : L ⊆ indices (C.labels z.q))
  (B : Type u) (sm : C.SmallArrows 𝔠) (mergers : C.HasMergers)
  (supplyI : Supplies h) (supplyS : Supplies t)


variable {m : ℕ} (a : Row (C.localGeometry B sm mergers supplyI supplyS) (coneLayout z.q z.qI_ne z.qS_ne hl) m)

/-- The old marker chart on the actual labelled diagram pairs. -/
def oldMarkerChart (localInput : (C.localGeometry B sm mergers supplyI supplyS).Local z.p a.input)
    (fixInput : ∀ g : Rotation h, On Lᶜ g → Motion.spin t g • a.input = a.input) :
    a.OldMarkerChart z.n := by
  let R := coneLayout z.q z.qI_ne z.qS_ne hl
  let u := R.act a.place.val (a.ref.chain.seq 0)
  have hu : u ∈ a.J := (a.place.property _).mpr (a.ref.chain.seq_mem 0)
  have huI : u.val.1 ≠ ⊤ := ne_top_of_le_ne_top z.qI_ne u.property.1
  refine {
    strip := z.markerCut
    intersection := fun v hv => z.markerCut_meets hv
    input_local := fun v _ =>
      (C.localGeometry B sm mergers supplyI supplyS).local_mono (z.markerCut_le_previous v) localInput
    low := fun s hs => z.pS.bound s ((C.inr_mem_labels (z.markerCut a.scope) s).mp hs)
    equivariant := C.localGeometry_equivariant B sm mergers supplyI supplyS
    endpts_eq := rfl
    fixes_diagram := C.spin_diagram
    fixes_input := fixInput
    bound := h (Condition.namedRoot u.val.1 huI)
    bounded := ?_ }
  intro i hi
  exact Condition.le_namedRoot huI i ((C.inl_mem_labels u.val i).mp (R.core_subset hu hi).1)

private theorem placed_height (j : ℕ) :
    t ((coneLayout z.q z.qI_ne z.qS_ne hl).root
      ((coneLayout z.q z.qI_ne z.qS_ne hl).act a.place.val (a.ref.chain.seq j))).2 = m := by
  let R := coneLayout z.q z.qI_ne z.qS_ne hl
  change t (R.root (R.act a.place.val (a.ref.chain.seq j))).2 = m
  have level := (R.perm a.place.val).levelS (R.root (a.ref.chain.seq j)).2
  exact (congrArg (fun i : I × S => t i.2)
    (R.root_move a.place.val (a.ref.chain.seq j))).trans (level.trans (a.ref.height j))

private theorem minimum_marker {u : Set.Iic z.q} (hu : u ∈ a.J) :
    m ≤ t ((coneLayout z.q z.qI_ne z.qS_ne hl).root u).2 := by
  let R := coneLayout z.q z.qI_ne z.qS_ne hl
  let g := R.act a.place.val
  obtain ⟨v, rfl⟩ := g.surjective u
  obtain ⟨i, hv⟩ := a.ref.chain.cofinal v ((a.place.property v).mp hu)
  exact (z.placed_height hl B sm mergers supplyI supplyS a i).ge.trans
    (R.marker_anti (g.monotone hv))

/-- A live old-marker name puts the corresponding next-marker diagram
in its ideal. The minimum marker level is therefore the next level. -/
theorem markerCut_step_level {T : Set a.K} {p : SumData h t B}
    {x : (system (Motion.sumProductAction B (C.onD h t))).Name}
    (hx : a.Live T p x)
    (old : (C.localGeometry B sm mergers supplyI supplyS).RepresentsAt
      (principal p) a.input a.rank a.scope.val (z.markerCut a.scope) x) :
    m = z.n + 1 := by
  obtain ⟨y, hy, he⟩ := old
  obtain ⟨v, hv⟩ := (hx p le_rfl).1
  let u := z.nextMarker a.scope
  have adm : (C.localGeometry B sm mergers supplyI supplyS).Admissible (principal p) a.input a.rank u.val y :=
    ⟨(C.localGeometry B sm mergers supplyI supplyS).local_mono (z.nextMarker_le_cut a.scope) hy.1, hy.2.1,
      memFirst_mono (z.nextMarker_le_cut a.scope) hy.2.2⟩
  have mem : u ∈ a.J := by
    rw [← hv.ideal hv.adm]
    exact ((C.localGeometry B sm mergers supplyI supplyS).mem_ideal_iff a.local_input a.cone hv.adm).mpr
      ⟨u, z.le_nextMarker a.scope, le_rfl, y, adm, he⟩
  have height : t ((coneLayout z.q z.qI_ne z.qS_ne hl).root u).2 = z.n + 1 := z.qS.root_level
  apply le_antisymm
  · exact (z.minimum_marker hl B sm mergers supplyI supplyS a mem).trans_eq height
  · let R := coneLayout z.q z.qI_ne z.qS_ne hl
    let top : Set.Iic z.q := ⊤
    have top_height : t (R.root top).2 = z.n + 1 := z.qS.root_level
    have htop : R.act a.place.val (a.ref.chain.seq 0) ≤ top := le_top
    exact top_height.ge.trans ((R.marker_anti htop).trans_eq
      (z.placed_height hl B sm mergers supplyI supplyS a 0))

/-- The concrete copy tests and the old-marker action give the parity
premise used by the condition-level edge rule at every data condition. -/
theorem good_proper {A₀ A₁ : Type*} [Uncountable A₀] [Uncountable A₁]
    (geom : a.ReplacementGeometry A₀ A₁)
    (markersRoot : geom.markersRoot = z.markerCut a.scope)
    (localInput : (C.localGeometry B sm mergers supplyI supplyS).Local z.p a.input)
    (fixInput : ∀ g : Rotation h, On Lᶜ g → Motion.spin t g • a.input = a.input)
    (b : Cut ↪ B) (T : Set a.K)
    (r : Code h m (system (Motion.sumProductAction B (C.onD h t))).Name →
      Code h m (system (Motion.sumProductAction B (C.onD h t))).Name → Prop)
    [IsWellOrder _ r] (p : SumData h t B) : (a.codes b T).Good r p := by
  intro q _ s occupied only
  let M := z.oldMarkerChart hl B sm mergers supplyI supplyS a localInput fixInput
  have marker_test (d : SumData h t B) (x : (system (Motion.sumProductAction B (C.onD h t))).Name) :
      (geom.replacementTests b T).markers d x ↔ a.ReplacementAt (M.strip a.scope) d x := by
    change a.ReplacementAt geom.markersRoot d x ↔ a.ReplacementAt (z.markerCut a.scope) d x
    rw [markersRoot]
  exact M.even_card b T (geom.replacementTests b T) marker_test
    (z.markerCut_step_level hl B sm mergers supplyI supplyS a)
    ⟨occupied, fun h hc => only _ h _ hc⟩


end
end Halving.Diagrams.Levels.Step
