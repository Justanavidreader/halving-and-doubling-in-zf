/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7.
A supported motion carries a row to its image scope with the same reference. -/

import Halving.ChartRow
import Halving.RowLinkMotion
import Halving.ConditionAssemblyCharts

open scoped Cardinal

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.Codes Halving.Cycles
open Halving.Forcing (imageIdeal)
open Halving.ConditionCodes

namespace Halving.Diagrams.Levels.Step

noncomputable section

universe u v

variable {I S : Type u} {h : I → ℕ} {t : S → ℕ} {C : Levels.{u}}
  {e : ∀ k, C.Hom (k + 1) k} (z : Step h t e) {L : Set I}

@[simp] theorem indexLevel_move (k : Placements z.q) (r : Set.Iic z.q) :
    z.indexLevel (coneAction z.q k r) = z.indexLevel r := by
  have hL : (∅ : Set I) ⊆ indices (C.labels z.p) := Set.empty_subset _
  change z.indexLevel ((z.rowLayout hL).act k r) = z.indexLevel r
  rw [← z.indexRoot_level hL, (z.rowLayout hL).root_move]
  exact ((z.rowLayout hL).perm k).levelI _ |>.trans (z.indexRoot_level hL r)

@[simp] theorem markerLevel_move (k : Placements z.q) (r : Set.Iic z.q) :
    z.markerLevel (coneAction z.q k r) = z.markerLevel r := by
  have hL : (∅ : Set I) ⊆ indices (C.labels z.p) := Set.empty_subset _
  change z.markerLevel ((z.rowLayout hL).act k r) = z.markerLevel r
  rw [← z.markerRoot_level hL, (z.rowLayout hL).root_move]
  exact ((z.rowLayout hL).perm k).levelS _ |>.trans (z.markerRoot_level hL r)

theorem minimumScope_move_iff (k : Placements z.q) (J : Set (Set.Iic z.q)) (r : Set.Iic z.q) :
    z.IsMinimumScope (coneAction z.q k '' J) (coneAction z.q k r) ↔ z.IsMinimumScope J r := by
  constructor
  · intro hr
    obtain ⟨s, hs, eq⟩ := hr.mem
    have e := (coneAction z.q k).injective eq
    refine ⟨e ▸ hs, fun s hs => ?_⟩
    simpa only [z.indexLevel_move, z.markerLevel_move] using
      hr.le _ (Set.mem_image_of_mem _ hs : coneAction z.q k s ∈ coneAction z.q k '' J)
  · intro hr
    refine ⟨Set.mem_image_of_mem _ hr.mem, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    simpa only [z.indexLevel_move, z.markerLevel_move] using hr.le s hs

variable {g : Motion h t} (hg : g ∈ fixOn h t (C.labels z.q) L)

/-- Take the pure permutation part of a supported motion. -/
def rowPlacement : Placements z.q :=
  ⟨Motion.relabel g.permI g.permS g.levelI g.levelS, ⟨rfl, hg.1⟩⟩

theorem rowFactor : Motion.spin t g.rot * (z.rowPlacement hg).val = g :=
  g.factor

abbrev rowMovedIdeal (J : Order.Ideal (Set.Iic z.q)) : Order.Ideal (Set.Iic z.q) :=
  imageIdeal (coneAction z.q (z.rowPlacement hg)) J

abbrev rowMovedScope (r : Set.Iic z.q) : Set.Iic z.q :=
  coneAction z.q (z.rowPlacement hg) r

theorem rowMovedScope_minimum {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q}
    (hr : z.IsMinimumScope (J : Set (Set.Iic z.q)) r) :
    z.IsMinimumScope (z.rowMovedIdeal hg J : Set (Set.Iic z.q)) (z.rowMovedScope hg r) := by
  change z.IsMinimumScope (coneAction z.q (z.rowPlacement hg) '' (J : Set (Set.Iic z.q))) _
  exact (z.minimumScope_move_iff (z.rowPlacement hg) (J : Set (Set.Iic z.q)) r).mpr hr

variable (hL : L ⊆ indices (C.labels z.p))

def rowPlace (J : Order.Ideal (Set.Iic z.q)) :
    (z.rowLayout hL).Place (J : Set (Set.Iic z.q)) (z.rowMovedIdeal hg J : Set (Set.Iic z.q)) :=
  ⟨z.rowPlacement hg, by
    intro s
    refine ⟨?_, Set.mem_image_of_mem _⟩
    rintro ⟨r, hr, he⟩
    exact ((coneAction z.q (z.rowPlacement hg)).injective he) ▸ hr⟩

theorem selected_movedLevel (b : Library (z.rowLayout hL)) (J : Order.Ideal (Set.Iic z.q)) :
    (b.selected (z.rowMovedIdeal hg J : Set (Set.Iic z.q))).1 = (b.selected (J : Set (Set.Iic z.q))).1 :=
  congrArg Sigma.fst (b.selected_eq (z.rowPlace hg hL J)).symm

include z hg hL in
theorem rowRotation_on : On Lᶜ g.rot :=
  fun i hi => ((mem_fixOn (z.exceptions_subset hL)).mp hg).2 i (not_not.mp hi)

variable (B : Type u) (sm : C.SmallArrows 𝔠) (mergers : C.HasMergers)
  (hi : Supplies h) (hs : Supplies t)

local notation "F" => C.localGeometry B sm mergers hi hs
local notation "R" => z.rowLayout hL

include hg in
theorem rowBase_fixed : (F).onD g z.q = z.q :=
  C.fixedD z.q g hg.1

theorem rowConeIso_eq :
    (F).coneIso (z.rowBase_fixed hg B sm mergers hi hs) = coneAction z.q (z.rowPlacement hg) :=
  OrderIso.ext (funext fun _ => Subtype.ext rfl)

variable {X : (system (Motion.sumProductAction B (C.onD h t))).Name}
  (hfix : ∀ g ∈ fixOn h t (C.labels z.p) L, g • X = X)

include hL hg hfix in
theorem rowInput_fixed : g • X = X :=
  hfix g <| (mem_fixOn hL).mpr
    ⟨fun l hl => hg.1 l (z.labels_subset hl), ((mem_fixOn (z.exceptions_subset hL)).mp hg).2⟩

variable (joins : C.HasJoins) (bound : C.LoopBound) (b : Library (z.rowLayout hL))
  {J : Order.Ideal (Set.Iic z.q)} {r : Set.Iic z.q} (hr : z.IsMinimumScope (J : Set (Set.Iic z.q)) r)

local notation "source" => z.row B sm mergers hi hs joins hL hfix bound b hr

/-- A row at the moved scope, read in the same rotation and code levels. -/
def rowMoved : Row F R (b.selected (J : Set (Set.Iic z.q))).1 :=
  z.rowAtLevel B sm mergers hi hs joins hL hfix bound b
    (z.rowMovedScope_minimum hg hr) (z.selected_movedLevel hg hL b J)

local notation "target" => z.rowMoved hg hL B sm mergers hi hs hfix joins bound b hr
local notation "placement" => z.rowPlace hg hL J

private theorem same_reference {c c' : Template R} (h : c = c') :
    c.2 = (congrArg Sigma.fst h.symm ▸ c'.2 : Reference R c.1) := by
  cases h
  rfl

theorem rowMoved_ref : (source).ref = (target).ref :=
  same_reference z hL (b.selected_eq (placement))

/-- Change the data order isomorphism along an equality while retaining
the original relation on representatives. -/
private def linkAtDataIso {P K K' : Type u} {X Code : Type v}
    [PartialOrder P] [AddCommGroup K] [AddAction K X] [AddCommGroup K'] [AddAction K' X]
    {A : ConditionCodes P K X Code} {A' : ConditionCodes P K' X Code}
    {a a' : P ≃o P} (h : a = a') (lk : Link A A' a) : Link A A' a' where
  rotation := lk.rotation
  rel := lk.rel
  mono := lk.mono
  lives := by cases h; exact lk.lives
  forth := lk.forth
  back := by cases h; exact lk.back
  shift_iff := by cases h; exact lk.shift_iff
  describes_iff := by cases h; exact lk.describes_iff

/-- A supported motion gives a link of the condition codes at any minimum
scope and its image. The placement transports the ideal, and the remaining
unpinning rotation acts simultaneously on the two name codes. -/
def row_linkMotion (bits : Cut ↪ B) (H : Set (source).K) :
    Link ((source).codes bits H)
      ((target).codes bits ((source).rotationEquiv (target) (placement) '' H))
      (Motion.sumAction h t B g) := by
  let M := Motion.spin t g.rot * (R).perm (placement).val
  have hM : M = g := z.rowFactor hg
  have base : (F).onD M z.q = z.q := hM.symm ▸ z.rowBase_fixed hg B sm mergers hi hs
  have fixed : M • X = X := hM.symm ▸ z.rowInput_fixed hg hL B hfix
  let tr (p : SumData h t B) :
      ((source).names p).Transport ((target).names (Motion.sumAction h t B M p)) :=
    (F).transport (C.localGeometry_equivariant B sm mergers hi hs)
      ((F).carries_principal M p) base fixed (nameRank X.raw)
      (source).local_input (target).local_input (source).cone (target).cone
  have diag (p : SumData h t B) (s : Set.Iic z.q) :
      (tr p).diag s = (R).act (placement).val s := by
    have h := congrArg (fun a => C.onD h t a s.val) hM
    exact Subtype.ext h
  let lk := (source).linkMotion (target) (placement) g.rot tr diag (fun _ _ => rfl) rfl bits H
    (z.rowMoved_ref hg hL B sm mergers hi hs hfix joins bound b hr) (z.rowRotation_on hg hL)
  exact linkAtDataIso (congrArg (Motion.sumAction h t B) hM) lk

/-- The link sends each live representative to the moved name. -/
theorem row_linkMotion_rel (bits : Cut ↪ B) (H : Set (source).K) (p : SumData h t B)
    (x y : (system (Motion.sumProductAction B (C.onD h t))).Name) :
    (z.row_linkMotion hg hL B sm mergers hi hs hfix joins bound b hr bits H).rel p x y ↔
      (source).Live H p x ∧ y = g • x := by
  change (source).Live H p x ∧ y = (Motion.spin t g.rot * (z.rowPlacement hg).val) • x ↔ _
  rw [z.rowFactor hg]

end

end Halving.Diagrams.Levels.Step
