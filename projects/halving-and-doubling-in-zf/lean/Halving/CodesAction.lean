/- Paper reference: Halving-and-doubling.latex, §6.
Invisible local rotations induce an action on the canonical ideal fibre. -/

import Halving.IdealsTransport
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Rotation on canonical fibres

The only input about the action concerns tests on individual names at
positions where a rotation is invisible. It is then invisible at every
weaker position. The action therefore preserves entire availability ideals.
It induces an action on the canonical fibre which can be read at *any*
such position in the ideal.
-/

namespace Halving.LocalNames

noncomputable section

universe d n u

variable {D : Type d} [PartialOrder D] {N : Type n} {U : Type u}
variable {A : LocalNames D N} {B : Set D} {d e : D} {a b : N}

/-- The name represents this point of the common fibre at the indicated position. -/
def Represents (A : LocalNames D N) (d : D) (a : N) (x : A.system.CanonicalFibre B) : Prop :=
  ∃ hd : d ∈ B, ∃ ha : A.adm d a, A.name a ha = (x.val d hd).val

theorem exists_rep (hd : d ∈ B) (x : A.system.CanonicalFibre B) :
    ∃ a, A.Represents d a x := by
  obtain ⟨a, ha, he⟩ := A.exists_name (x.val d hd).val
  exact ⟨a, hd, ha, he⟩

namespace Represents

variable {x y : A.system.CanonicalFibre B}

theorem mem (hx : A.Represents d a x) : d ∈ B := hx.choose
theorem adm (hx : A.Represents d a x) : A.adm d a := hx.choose_spec.choose

theorem at_pos (hx : A.Represents d a x) (hd : d ∈ B) (ha : A.adm d a) :
    A.name a ha = (x.val d hd).val := hx.choose_spec.choose_spec

theorem unique (hx : A.Represents d a x) (hy : A.Represents d a y) : x = y :=
  (A.system.toCanonical hx.mem).symm.injective
    (Subtype.ext ((hx.at_pos hx.mem hx.adm).symm.trans (hy.at_pos hx.mem hx.adm)))

theorem eq (hx : A.Represents d a x) (hy : A.Represents d b x) : A.eq d a b :=
  (A.name_eq hx.adm hy.adm).mp ((hx.at_pos hx.mem hx.adm).trans
    (hy.at_pos hx.mem hy.adm).symm)

theorem congr (hx : A.Represents d a x) (hb : A.adm d b) (he : A.eq d a b) :
    A.Represents d b x :=
  ⟨hx.mem, hb, ((A.name_eq _ _).mpr he).symm.trans (hx.at_pos hx.mem hx.adm)⟩

theorem lower (hx : A.Represents e a x) (h : d ≤ e) (hd : d ∈ B) :
    A.Represents d a x := by
  refine ⟨hd, A.mono h hx.adm, ?_⟩
  rw [← A.system_incl_name h a hx.adm, hx.at_pos hx.mem _]
  exact ((A.system.same_incl h _).trans (x.property.2 _ hx.mem _ hd)).eq

theorem ideal (hx : A.Represents d a x) (ha : A.adm d a) :
    A.system.ideal d (A.name a ha) = B := by
  rw [hx.at_pos hx.mem ha]
  exact (x.val _ _).property

theorem of_ideal {ha : A.adm d a} (eq : A.system.ideal d (A.name a ha) = B) :
    ∃ x : A.system.CanonicalFibre B, A.Represents d a x := by
  have hd : d ∈ B := eq ▸ A.system.self_mem _
  let u : A.system.Fibre B d := ⟨A.name a ha, eq⟩
  refine ⟨A.system.toCanonical hd u, hd, ha, ?_⟩
  change u.val = (A.system.transport hd hd u).val
  rw [A.system.transport_refl]

/-- This is the concrete action of a change of generic on representatives. -/
theorem move_iff {A' : LocalNames D N} (T : A.Transport A') :
    A'.Represents (T.diag d) (T.name a) (T.canonical B x) ↔ A.Represents d a x := by
  have mem : T.diag d ∈ T.diag '' B ↔ d ∈ B :=
    ⟨fun ⟨_, hi, he⟩ => T.diag.injective he ▸ hi, Set.mem_image_of_mem _⟩
  have h (hd : d ∈ B) : ((T.canonical B x).val (T.diag d) (mem.mpr hd)).val =
      T.rep d (x.val d hd).val := by
    rw [T.canonical_at hd]
    change (A'.system.transport _ _ (T.fibre B d (x.val d hd))).val = _
    rw [A'.system.transport_refl, T.fibre_val]
  constructor
  · rintro ⟨hd, ha, he⟩
    have h' := mem.mp hd
    rw [h h'] at he
    exact ⟨h', (T.adm_iff _ _).mpr ha, (T.rep d).injective he⟩
  · rintro ⟨hd, ha, he⟩
    exact ⟨mem.mpr hd, (T.adm_iff _ _).mp ha,
      (congrArg (T.rep d) he).trans (h hd).symm⟩

end Represents

variable [AddCommGroup U] [AddAction U N] {K : AddSubgroup U} {low : D → Prop}

/-- Covariance of the two local tables under rotations at the *same* generic. -/
structure Invisible (A : LocalNames D N) (K : AddSubgroup U) (low : D → Prop) : Prop where
  weaker : ∀ {d e}, d ≤ e → low d → low e
  adm : ∀ {d}, low d → ∀ g ∈ K, ∀ {a}, A.adm d a → A.adm d (g +ᵥ a)
  eq : ∀ {d}, low d → ∀ g ∈ K, ∀ {a b}, A.adm d a → A.adm d b →
    A.eq d a b → A.eq d (g +ᵥ a) (g +ᵥ b)

namespace Invisible

variable (V : A.Invisible K low) {x y : A.system.CanonicalFibre B}

theorem ideal_le (h : low d) (g : U) (hg : g ∈ K) (ha : A.adm d a) :
    A.system.ideal d (A.name a ha) ⊆
      A.system.ideal d (A.name _ (V.adm h g hg ha)) := by
  rintro r ⟨s, hs, hr, H⟩
  obtain ⟨b, hb, he⟩ := (A.descends_name_iff _ ha hs).mp H
  exact ⟨s, hs, hr, (A.descends_name_iff _ _ hs).mpr
    ⟨_, V.adm (V.weaker hs h) g hg hb, V.eq h g hg (A.mono hs hb) ha he⟩⟩

theorem ideal_eq (h : low d) (g : U) (hg : g ∈ K) (ha : A.adm d a) :
    A.system.ideal d (A.name _ (V.adm h g hg ha)) =
      A.system.ideal d (A.name a ha) := by
  apply Set.Subset.antisymm _ (V.ideal_le h g hg ha)
  have h' := V.ideal_le h (-g) (K.neg_mem hg) (V.adm h g hg ha)
  simpa only [neg_vadd_vadd] using h'

include V

theorem exists_rotated (h : low d) (g : U) (hg : g ∈ K) (hx : A.Represents d a x) :
    ∃ y : A.system.CanonicalFibre B, A.Represents d (g +ᵥ a) y :=
  Represents.of_ideal ((V.ideal_eq h g hg hx.adm).trans (hx.ideal _))

/-- Agreement after changing to a weaker representative follows from the
equality table at the stronger position. -/
theorem compatible (he : d ≤ e) (h : low d) {g : U} (hg : g ∈ K)
    (ha : A.Represents d a x) (hb : A.Represents e b x)
    (hy : A.Represents e (g +ᵥ b) y) : A.Represents d (g +ᵥ a) y :=
  (hy.lower he ha.mem).congr (V.adm h g hg ha.adm)
    (V.eq h g hg (A.mono he hb.adm) ha.adm ((hb.lower he ha.mem).eq ha))

/-- Rotate once at any good position, then compare with all others by
passing to a common weaker position in the ideal. -/
theorem all_positions (base : ∃ d ∈ B, low d) (g : U) (hg : g ∈ K)
    (x : A.system.CanonicalFibre B) :
    ∃ y : A.system.CanonicalFibre B, ∀ d, low d → ∀ a, A.Represents d a x →
      A.Represents d (g +ᵥ a) y := by
  obtain ⟨d, hd, ld⟩ := base
  obtain ⟨a, ha⟩ := exists_rep hd x
  obtain ⟨y, hy⟩ := V.exists_rotated ld g hg ha
  refine ⟨y, ?_⟩
  intro e le b hb
  obtain ⟨s, hs, hds, hes⟩ := (A.system.canonical_ideal x).2.2 _ hd _ hb.mem
  obtain ⟨c, hc⟩ := exists_rep hs x
  obtain ⟨z, hz⟩ := V.exists_rotated (V.weaker hds ld) g hg hc
  have yz := hy.unique (V.compatible hds ld hg ha hc hz)
  exact yz.symm ▸ V.compatible hes le hg hb hc hz

variable (base : ∃ d ∈ B, low d)

/-- Action of all the invisible rotations on the common fibre. -/
def rotated (g : U) (hg : g ∈ K) (x : A.system.CanonicalFibre B) :=
  (V.all_positions base g hg x).choose

theorem rotated_rep (h : low d) (g : U) (hg : g ∈ K) (hx : A.Represents d a x) :
    A.Represents d (g +ᵥ a) (V.rotated base g hg x) :=
  (V.all_positions base g hg x).choose_spec _ h _ hx

/-- In the application the subgroup `H` uses just the sites common to the ideal. -/
@[instance_reducible] def action (H : AddSubgroup U) (sub : H ≤ K) : AddAction H (A.system.CanonicalFibre B) where
  vadd g x := V.rotated base g.val (sub g.property) x
  zero_vadd x := by
    obtain ⟨d, hd, ld⟩ := show ∃ d ∈ B, low d from base
    obtain ⟨a, ha⟩ := exists_rep hd x
    have h' := V.rotated_rep base ld 0 K.zero_mem ha
    rw [zero_vadd] at h'
    exact h'.unique ha
  add_vadd g l x := by
    obtain ⟨d, hd, ld⟩ := show ∃ d ∈ B, low d from base
    obtain ⟨a, ha⟩ := exists_rep hd x
    have f := V.rotated_rep base ld (g.val + l.val) (sub (g + l).property) ha
    have e := V.rotated_rep base ld g.val (sub g.property)
      (V.rotated_rep base ld l.val (sub l.property) ha)
    rw [add_vadd] at f
    exact f.unique e

end Invisible
end
end Halving.LocalNames
