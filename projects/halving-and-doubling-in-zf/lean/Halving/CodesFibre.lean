/- Paper reference: Halving-and-doubling.latex, §6.
Rotations supported outside the common site set disappear at a weaker diagram. -/

import Halving.CodesMotion
import Halving.CodesAction

/-!
# The actual support of the rotation action

For an ideal of diagrams and a finite rotation, one can pass to a weaker
diagram where that rotation has lost every coordinate outside the common
site set. Thus the action of an invisible rotation is the action of its
restriction to the common site set. The argument applies to the actual
symmetric names of the forcing system.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v g d w

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}
variable {G : Type g} [Group G] {D : Type d} [PartialOrder D]
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
variable {L : Set I} {m : ℕ}

namespace Layout

variable (R : Layout h t L G D) {B : Set D}

/-- Sufficiently low marker level for the invisible rotations. -/
def low (m : ℕ) (d : D) := t (R.root d).2 ≤ m

theorem low_anti {d e : D} (hde : d ≤ e) (hd : R.low m d) : R.low m e :=
  (R.marker_anti hde).trans hd

theorem low_move (p : G) (d : D) : R.low m (R.act p d) ↔ R.low m d := by
  simp only [low, R.root_move, Motion.levelS]

/-- The common subgroup is contained in the group of unpinned rotations. -/
theorem sub (base : ∃ d ∈ B, R.low m d) :
    rotationGroup h (R.core B) m ≤ rotationGroup h Lᶜ m := by
  obtain ⟨d, hd, _⟩ := base
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, On.mono hy (fun _ hi => (R.core_subset hd hi).2), rfl⟩

/-- A weaker position discards every one of finitely many
nonpersistent coordinates simultaneously. -/
theorem discard (directed : DirectedOn (· ≤ ·) B) {d : D} (hd : d ∈ B) (s : Finset I) :
    ∃ e ∈ B, d ≤ e ∧ ∀ i ∈ s, i ∈ R.available e → i ∈ R.core B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨d, hd, le_rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨e, he, hde, good⟩ := ih
    by_cases hi : i ∈ R.core B
    · refine ⟨e, he, hde, ?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact good _ hj h
    · simp only [core, Set.mem_iInter] at hi
      push Not at hi
      obtain ⟨a, ha, hai⟩ := hi
      obtain ⟨b, hb, heb, hab⟩ := directed e he a ha
      refine ⟨b, hb, hde.trans heb, ?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hai (R.available_anti hab h)).elim
      · exact good _ hj (R.available_anti heb h)

/-- Agreement on *all* sites of the weaker position, including the pins. -/
theorem restrict_agrees (directed : DirectedOn (· ≤ ·) B) {d : D} (hd : d ∈ B)
    {g : Rotation h} (hg : On Lᶜ g) :
    ∃ e ∈ B, d ≤ e ∧ ∀ i ∈ indices (R.labels e), restrict (R.core B) g i = g i := by
  classical
  obtain ⟨e, he, hde, good⟩ := R.discard directed hd g.support
  refine ⟨e, he, hde, ?_⟩
  intro i hi
  by_cases hc : i ∈ R.core B
  · exact restrict_mem _ hc
  · rw [restrict_notMem _ hc]
    by_cases hp : i ∈ L
    · exact (hg i (fun h' => h' hp)).symm
    · exact (not_ne_iff.mp (fun hn => hc (good i (DFinsupp.mem_support_iff.mpr hn)
        ⟨hi, hp⟩))).symm

end Layout

/-- The two single-name hypotheses used by the concrete construction.
The first expresses locality. The second concerns only the tests of
admissibility and equality at a diagram of sufficiently low marker level. -/
structure LocalFacts (R : Layout h t L G D) (r : Motion h t →* (P ≃o P))
    (m : ℕ) (A : LocalNames D (system r).Name) : Prop where
  fixed : ∀ d a, A.adm d a → ∀ g ∈ Fix h t (R.labels d), g • a = a
  invisible : A.Invisible (rotationGroup h Lᶜ m) (R.low m)

namespace LocalFacts

variable {R : Layout h t L G D} {A : LocalNames D (system r).Name}
variable {B : Set D} (V : LocalFacts R r m A)
variable {d : D} {a : (system r).Name} {x : A.system.CanonicalFibre B}

include V in
theorem fixed_iff {g : Motion h t} (hg : g ∈ Fix h t (R.labels d)) :
    A.Represents d (g • a) x ↔ A.Represents d a x := by
  constructor
  · intro hx
    have h' := V.fixed _ _ hx.adm g⁻¹ ((Fix _ _ _).inv_mem hg)
    rw [inv_smul_smul] at h'
    exact h'.symm ▸ hx
  · intro hx
    rw [V.fixed _ _ hx.adm _ hg]
    exact hx

include V in
theorem same_motion {p q : Motion h t} (he : q * p⁻¹ ∈ Fix h t (R.labels d)) :
    A.Represents d (q • a) x ↔ A.Represents d (p • a) x := by
  simpa only [mul_smul, inv_smul_smul] using
    V.fixed_iff (a := p • a) (x := x) he

include V in
theorem same_spin {g k : Rotation h} (he : ∀ i ∈ indices (R.labels d), g i = k i) :
    A.Represents d (g +ᵥ a) x ↔ A.Represents d (k +ᵥ a) x := by
  have hg : Motion.spin t (g - k) ∈ Fix h t (R.labels d) := by
    refine mem_Fix.mpr ⟨by simp, ?_⟩
    intro i hi
    simp [he i hi]
  have h' := V.fixed_iff (a := k +ᵥ a) (x := x) hg
  rw [← name_vadd r, ← add_vadd, sub_add_cancel] at h'
  exact h'

variable (base : ∃ d ∈ B, R.low m d)

/-- The acting group is exactly `2^m A_{J ∖ L}`. -/
@[instance_reducible] def action :
    AddAction (rotationGroup h (R.core B) m) (A.system.CanonicalFibre B) :=
  V.invisible.action base _ (R.sub base)

include V base in
theorem projected {g : Rotation h} (hg : g ∈ rotationGroup h Lᶜ m)
    (x : A.system.CanonicalFibre B) :
    V.invisible.rotated base g hg x =
      V.invisible.rotated base (restrict (R.core B) g)
        (R.sub base (restrict_mem_rotationGroup hg)) x := by
  obtain ⟨d, hd, ld⟩ := show ∃ d ∈ B, R.low m d from base
  obtain ⟨e, he, hde, agree⟩ := R.restrict_agrees (A.system.canonical_ideal x).2.2 hd
    (on_of_mem_rotationGroup hg)
  obtain ⟨a, ha⟩ := LocalNames.exists_rep he x
  have le := R.low_anti hde ld
  exact (V.invisible.rotated_rep _ le g hg ha).unique
    ((V.same_spin agree).mp (V.invisible.rotated_rep _ le _
      (R.sub base (restrict_mem_rotationGroup hg)) ha))

theorem descend {g : Rotation h} (hg : g ∈ rotationGroup h Lᶜ m)
    (ld : R.low m d) (hx : A.Represents d a x) :
    letI := V.action base
    A.Represents d (g +ᵥ a)
      ((⟨restrict (R.core B) g, restrict_mem_rotationGroup hg⟩ :
        rotationGroup h (R.core B) m) +ᵥ x) := by
  change A.Represents d (g +ᵥ a)
    (V.invisible.rotated base (restrict (R.core B) g)
      (R.sub base (restrict_mem_rotationGroup hg)) x)
  rw [← V.projected base hg]
  exact V.invisible.rotated_rep base ld g hg hx

end LocalFacts
end
end Halving.Codes
