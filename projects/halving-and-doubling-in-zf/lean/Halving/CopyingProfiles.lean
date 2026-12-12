/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5 and Appendix A, (11).
The exact cone intersections give the required replacement tests. -/

import Halving.CopyingPlacing
import Halving.DiagramsScheduleProfiles

/-!
# Recovering the insertion request from an actual ideal

Only positions on the first axis are used. The second diagram is kept
fixed as we read this axis. The repeated-insertion theorem then constructs
the loops used by both concrete placement lemmas.
-/

namespace Halving.Copying

open Diagrams Diagrams.Levels

noncomputable section
universe u z w

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- The first-coordinate trace of the ideal, with the other position fixed. -/
def axis (r : C.Diagram h) {p : C.Condition h} (q : Set.Iic p) {p' : C.Condition t}
    (r' : Set.Iic p') {q' : Set.Iic p'} (Z : Set (Set.Iic (q,q'))) :
    Set (C.Arrow r.level) :=
  {a | ∃ z ∈ Z, z.val.1.val = (r.sub a : C.Condition h) ∧ z.val.2 = r'}

namespace Axis

variable {r : C.Diagram h} {p : C.Condition h} {q : Set.Iic p}
    {p' : C.Condition t} {r' q' : Set.Iic p'} {Z : Set (Set.Iic (q,q'))}

theorem lower (hz : IsLowerSet Z) : IsLowerSet (axis r q r' Z) := by
  rintro b a ab ⟨z,hz',e,f⟩
  have le : (r.sub a : C.Condition h) ≤ z.val.1.val := by
    rw [e]
    exact WithTop.coe_le_coe.mpr ((r.sub_le_iff _ _).mpr ab)
  let x : Set.Iic p := ⟨r.sub a, le.trans z.val.1.property⟩
  let y : Set.Iic (q,q') := ⟨(x,z.val.2), le.trans z.property.1, z.property.2⟩
  exact ⟨y,hz (show y ≤ z from ⟨le,le_rfl⟩) hz',rfl,f⟩

theorem bounded {a : C.Arrow r.level} (eq : q.val = (r.sub a : C.Condition h)) :
    ∀ x ∈ axis r q r' Z, x ≤ a := by
  rintro x ⟨z,_,e,_⟩
  have le : z.val.1.val ≤ q.val := z.property.1
  rw [e,eq] at le
  exact (r.sub_le_iff _ _).mp (WithTop.coe_le_coe.mp le)

theorem directed {a : C.Arrow r.level} (eq : q.val = (r.sub a : C.Condition h))
    (hz : IsLowerSet Z) (direct : DirectedOn (· ≤ ·) Z) :
    DirectedOn (· ≤ ·) (axis r q r' Z) := by
  rintro x ⟨s,hs,es,fs⟩ y ⟨w,hw,ew,_⟩
  obtain ⟨v,hv,sv,wv⟩ := direct s hs w hw
  have le : v.val.1.val ≤ (r.sub a : C.Condition h) := eq ▸
    (show v.val.1.val ≤ q.val from v.property.1)
  obtain ⟨d,hd,_⟩ := WithTop.le_coe_iff.mp le
  have xd : (r.sub x : C.Condition h) ≤ (d : C.Condition h) := by
    rw [← es,← hd]
    exact sv.1
  have yd : (r.sub y : C.Condition h) ≤ (d : C.Condition h) := by
    rw [← ew,← hd]
    exact wv.1
  obtain ⟨b,rfl⟩ := r.le_iff.mp ((r.le_sub x).trans (WithTop.coe_le_coe.mp xd))
  let z : Set.Iic (q,q') := ⟨(v.val.1,s.val.2),v.property.1,s.property.2⟩
  refine ⟨b, ⟨z,hz (show z ≤ v from ⟨le_rfl,sv.2⟩) hv,hd,fs⟩,?_,?_⟩
  · exact (r.sub_le_iff _ _).mp (WithTop.coe_le_coe.mp xd)
  · exact (r.sub_le_iff _ _).mp (WithTop.coe_le_coe.mp yd)

end Axis

namespace Probes

variable {r : C.Diagram h} {A : Type w} (P : Probes r A)

/-- The exact same insertion family works for all elements of a fibre.
Only the trace of its defining ideal is needed to recover their common
profile. -/
theorem stageProfile (joins : C.HasJoins) {p' : C.Condition t}
    {X : Set.Iic P.base × Set.Iic p' → Type z} (F : LocalSystem _ X)
    {r' q' : Set.Iic p'} (le : r' ≤ q') (Z : Set (Set.Iic (P.marked,q')))
    (trace : P.U = axis r P.marked r' Z)
    (x : (P.stage joins F le Z).Fibre) :
    (P.stage joins F le Z).Profile x := by
  let S := P.stage joins F le Z
  intro d hd hq
  let y : Set.Iic (P.marked,q') := ⟨(d,r'),hq,le⟩
  have hy : S.here ≤ y := ⟨hd,le_rfl⟩
  have iff : y ∈ Z ↔ (d,r') ∈ F.ideal (P.start,r') x.val := by
    have e := S.mem_cone hy x.val
    rw [x.property] at e
    exact e
  erw [← iff]
  change y ∈ Z ↔ d.val ∈ (fun a ↦ (r.sub a : C.Condition h)) '' P.U
  constructor
  · intro hz
    obtain ⟨w,ew,_⟩ := WithTop.le_coe_iff.mp
      (show d.val ≤ (r.sub P.a : C.Condition h) from hq)
    have rw' : (r : C.Condition h) ≤ (w : C.Condition h) := by rw [← ew]; exact hd
    obtain ⟨a,rfl⟩ := r.le_iff.mp (WithTop.coe_le_coe.mp rw')
    exact ⟨a, trace.symm ▸ (show a ∈ axis r P.marked r' Z from ⟨y,hz,ew,rfl⟩), ew.symm⟩
  · rintro ⟨a,ha,e⟩
    rw [trace] at ha
    obtain ⟨w,hw,ef,es⟩ := ha
    have : w = y := Subtype.ext (Prod.ext (Subtype.ext (ef.trans e)) es)
    exact this ▸ hw

section Scheduled

variable {T : Type} [LinearOrder T] [WellFoundedLT T] {D : Chart T}
  {I₀ J₀ : Type} {h₀ : I₀ → ℕ} {t₀ : J₀ → ℕ}
  (R : Chart.Recurrent D) (sch : Schedule T) (reg : D.Regular)
  (d : D.C.Diagram h₀) {n : ℕ} (a : D.C.Hom d.level (n+1)) (e : D.C.Hom (n+1) n)

/-- The old and marked positions in the actual diagram order. -/
abbrev previous : D.C.Condition h₀ := d.sub ⟨n,D.C.mul a e⟩

abbrev current : Set.Iic (previous d a e) :=
  ⟨d.sub ⟨n+1,a⟩,WithTop.coe_le_coe.mpr ((d.sub_le_iff _ _).mpr ⟨e,rfl⟩)⟩

abbrev startAt : Set.Iic (previous d a e) :=
  ⟨d,WithTop.coe_le_coe.mpr (d.le_sub _)⟩

omit [WellFoundedLT T] in
theorem start_le : startAt d a e ≤ current d a e :=
  WithTop.coe_le_coe.mpr (d.le_sub _)

variable {b : D.C.Condition t₀} {d' q' : Set.Iic b}
  (le : d' ≤ q') (Z : Set (Set.Iic (current d a e,q')))
  (present : (⟨(startAt d a e,d'),start_le d a e,le⟩ :
    Set.Iic (current d a e,q')) ∈ Z)
  (lower : IsLowerSet Z) (dir : DirectedOn (· ≤ ·) Z)
  (minimal : ∀ x ∈ axis d (current d a e) d' Z, x.dst = d.level)

omit [WellFoundedLT T] in
include present in
theorem axis_nonempty : (axis d (current d a e) d' Z).Nonempty :=
  ⟨⟨_,D.C.one _⟩,_,present,congrArg (fun y : D.C.Diagram h₀ ↦
    (y : D.C.Condition h₀)) d.sub_one.symm,rfl⟩

/-- Build, rather than postulate, the probes for one ideal in a recurrent
chart. Minimality of levels enters only through the loop requirement. -/
def scheduled (present' : (⟨(startAt d a e,d'),start_le d a e,le⟩ :
    Set.Iic (current d a e,q')) ∈ Z)
    (lower' : IsLowerSet Z) (dir' : DirectedOn (· ≤ ·) Z)
    (minimal' : ∀ x ∈ axis d (current d a e) d' Z, x.dst = d.level) :
    Probes d T :=
  let copies := R.copies sch reg a e (axis d (current d a e) d' Z)
    (axis_nonempty d a e le Z present')
    (Axis.directed (a := ⟨_,a⟩) rfl lower' dir') (Axis.lower lower')
    (Axis.bounded rfl) minimal'
  { a := ⟨_,a⟩
    b := ⟨_,D.C.mul a e⟩
    ab := ⟨e,rfl⟩
    U := axis d (current d a e) d' Z
    loop := copies.choose
    fix := copies.choose_spec.1
    profile := copies.choose_spec.2.1
    outside := copies.choose_spec.2.2.1
    pairs := copies.choose_spec.2.2.2 }

local notation "P₀" => scheduled R sch reg d a e le Z present lower dir minimal

/-- Every member of this exact fibre has the profile required by
Stage.copying. The profile is not an additional witness hypothesis. -/
theorem scheduled_profile
    {X : Set.Iic (previous d a e) × Set.Iic b → Type z} (F : LocalSystem _ X)
    (x : ((P₀).stage D.joins F le Z).Fibre) : ((P₀).stage D.joins F le Z).Profile x :=
  (P₀).stageProfile D.joins F le Z rfl x

end Scheduled
end Probes

end
end Halving.Copying
