/- Paper reference: Halving-and-doubling.latex, §6.
Rotation actions at two marker levels agree where both are defined. -/

import Halving.CodesAction
import Halving.OrbitsLocal

/-!
# Invisible rotations on a local name quotient

The original and the enlarged marker diagrams need not have the same level.
For rotations present at both levels the two actions agree after including the
representation from the smaller diagram.
-/

namespace Halving.LocalNames.Invisible

universe d n u

variable {D : Type d} [PartialOrder D] {N : Type n} {U : Type u}
    [AddCommGroup U] [AddAction U N] {A : LocalNames D N}
    {K L : AddSubgroup U} {low small : D → Prop} {s t : D}
    (V : A.Invisible K low) (hs : low s)

/-- Change a local class by changing the representative name. -/
def spinRep (g : U) (hg : g ∈ K) : A.Rep s → A.Rep s :=
  Quotient.lift (fun a => A.name (g +ᵥ a.val) (V.adm hs g hg a.property))
    (fun a b he => (A.name_eq _ _).mpr (V.eq hs g hg a.property b.property he))

@[simp] theorem spinRep_name (g : U) (hg : g ∈ K) (a : N) (ha : A.adm s a) :
    V.spinRep hs g hg (A.name a ha) = A.name (g +ᵥ a) (V.adm hs g hg ha) := rfl

/-- Every weakening test on the diagram is preserved. -/
theorem spinRep_ideal (g : U) (hg : g ∈ K) (x : A.Rep s) :
    A.system.ideal s (V.spinRep hs g hg x) = A.system.ideal s x := by
  obtain ⟨a, ha, rfl⟩ := A.exists_name x
  exact V.ideal_eq hs g hg ha

/-- Same-generic action of a subgroup of the invisible rotations. -/
@[instance_reducible] def repAction (H : AddSubgroup U) (sub : H ≤ K) :
    AddAction H (A.Rep s) where
  vadd g := V.spinRep hs g.val (sub g.property)
  zero_vadd x := by
    obtain ⟨a, ha, rfl⟩ := A.exists_name x
    change V.spinRep hs 0 K.zero_mem (A.name a ha) = _
    simp
  add_vadd g k x := by
    obtain ⟨a, ha, rfl⟩ := A.exists_name x
    change V.spinRep hs (g.val + k.val) _ (A.name a ha) =
      V.spinRep hs g.val _ (V.spinRep hs k.val _ (A.name a ha))
    simp [add_vadd]

theorem repAction_ideal (H : AddSubgroup U) (sub : H ≤ K) (g : H) (x : A.Rep s) :
    let _ := V.repAction hs H sub
    A.system.ideal s (g +ᵥ x) = A.system.ideal s x :=
  V.spinRep_ideal hs _ (sub g.property) x

/-- Compare actions at two levels across a weakening. The invisible
subgroups can differ, but the two elements must be the same rotation. -/
theorem spinRep_incl (W : A.Invisible L small) (ht : small t) (a : s ≤ t)
    (g k : U) (hg : g ∈ K) (hk : k ∈ L) (eq : g = k) (x : A.Rep t) :
    A.system.incl a (W.spinRep ht k hk x) = V.spinRep hs g hg (A.system.incl a x) := by
  subst k
  obtain ⟨z, hz, rfl⟩ := A.exists_name x
  rfl

/-- Evaluate the action on the common fibre at one low diagram. -/
theorem spinRep_canonical {B : Set D} (mem : s ∈ B) (base : ∃ r ∈ B, low r)
    (g : U) (hg : g ∈ K) (x : A.system.CanonicalFibre B) :
    V.spinRep hs g hg (x.val s mem).val = ((V.rotated base g hg x).val s mem).val := by
  obtain ⟨a, ha⟩ := exists_rep mem x
  rw [← ha.at_pos mem ha.adm]
  exact (V.rotated_rep base hs g hg ha).at_pos mem _

end Halving.LocalNames.Invisible
