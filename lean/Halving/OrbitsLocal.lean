/- Paper reference: Halving-and-doubling.latex, §6.
The old-marker action is constructed only on the part represented over the old markers. -/

import Halving.OrbitsCopying

/-!
# The old marker action from one local diagram

On the marker-copying stage the first coordinate is the marker coordinate,
and `(p,h)` is the old-marker diagram with the entire index diagram retained.
The larger group acts there, rather than on all representatives at `(r,h)`.
This module constructs its action on the old part of the common fibre.
-/

namespace Halving

universe d e z a u x y

namespace Copying.Stage

variable {D : Type d} [PartialOrder D] {E : Type e} [PartialOrder E]
    {Z : D × E → Type z} {A : Type a} (S : Stage Z A)

/-- The condition at the point of the chosen cofinal sequence. -/
abbrev here : Set.Iic (S.q, S.k) := ⟨(S.r, S.h), S.layout.rq, S.hk⟩

/-- The marker replacement by the original marker diagram. -/
abbrev old : S.r ≤ S.p := S.layout.rq.trans S.layout.qp

/-- Include a representative using the old marker diagram. -/
def includeOld : Z (S.p, S.h) → Z (S.r, S.h) :=
  S.sys.incl (show (S.r, S.h) ≤ (S.p, S.h) from ⟨S.old, le_rfl⟩)

theorem includeOld_injective : Function.Injective S.includeOld :=
  S.sys.inj _

/-- On comparable positions, the restricted and unrestricted ideals agree. -/
theorem mem_cone {t : Set.Iic (S.q, S.k)} (ht : S.here ≤ t) (w : Z (S.r, S.h)) :
    t ∈ (S.sys.restrictCompatible (S.q, S.k) S.joins).ideal S.here w ↔
      t.val ∈ S.sys.ideal (S.r, S.h) w := by
  rw [← (S.sys.restrictCompatible _ S.joins).descends_iff _ ht,
    S.sys.restrictCompatible_descends_iff, S.sys.descends_iff]

theorem old_iff (x : S.Fibre) :
    ¬ S.Missing x ↔ ∃ w, S.includeOld w = x.val := by
  rw [Missing, not_not, ← S.sys.descends_iff x.val
    (show (S.r, S.h) ≤ (S.p, S.h) from ⟨S.old, le_rfl⟩)]
  rfl

theorem weakened_marker {x : S.Fibre} (hx : ¬ S.Missing x) :
    (S.q, S.h) ∈ S.sys.ideal (S.r, S.h) x.val := by
  have hp : (S.p, S.h) ∈ S.sys.ideal (S.r, S.h) x.val := not_not.mp hx
  exact S.sys.ideal_lower _ (show (S.q, S.h) ≤ (S.p, S.h) from ⟨S.layout.qp, le_rfl⟩) hp

/-- In a proper ideal, a point passing the marker test must fail even
the weakening to the next index root. -/
theorem no_other {x : S.Fibre} (proper : S.ideal ≠ Set.univ) (hx : ¬ S.Missing x) :
    (S.r, S.k) ∉ S.sys.ideal (S.r, S.h) x.val := by
  intro hi
  have hp := both_replacements S.sys x.val (S.weakened_marker hx) hi
  let F := S.sys.restrictCompatible (S.q, S.k) S.joins
  have top : (⊤ : Set.Iic (S.q, S.k)) ∈ F.ideal S.here x.val :=
    (S.mem_cone le_top _).mpr hp
  apply proper
  rw [← x.property]
  exact Set.eq_univ_of_forall (fun _ => F.ideal_lower _ le_top top)

/-- A point using the original markers witnesses equality with the level
of the next marker diagram, by minimality of the current level. -/
theorem marker_level {x : S.Fibre} (hx : ¬ S.Missing x) (level : D → ℕ)
    (minimal : ∀ u (h : u ≤ S.q), S.r ≤ u →
      (⟨(u, S.h), h, S.hk⟩ : Set.Iic (S.q, S.k)) ∈ S.ideal → level u = level S.r) :
    level S.r = level S.q := by
  apply Eq.symm
  apply minimal _ le_rfl S.layout.rq
  rw [← x.property]
  exact (S.mem_cone (show S.here ≤ ⟨(S.q, S.h), le_rfl, S.hk⟩ from ⟨S.layout.rq, le_rfl⟩)
    _).mpr (S.weakened_marker hx)

/-- The full availability test on a representative using the old markers
reduces to the test in the index coordinate alone. -/
theorem old_test (w : Z (S.p, S.h)) {m : D} (hm : m ≤ S.q) (b : E) :
    (m,b) ∈ S.sys.ideal (S.r, S.h) (S.includeOld w) ↔
      (S.p,b) ∈ S.sys.ideal (S.p, S.h) w := by
  unfold includeOld
  rw [S.sys.ideal_incl, factors S.sys w m b]
  exact and_iff_right (S.sys.ideal_lower w
    (show (m, S.h) ≤ (S.p, S.h) from ⟨hm.trans S.layout.qp, le_rfl⟩) (S.sys.self_mem w))

/-- Thus a rotation preserving the old index tests preserves the exact
ideal upstairs, including its incomparable members. -/
theorem old_ideal_eq {w w' : Z (S.p, S.h)}
    (he : ∀ b, S.h ≤ b → b ≤ S.k →
      ((S.p,b) ∈ S.sys.ideal (S.p, S.h) w ↔ (S.p,b) ∈ S.sys.ideal (S.p, S.h) w')) :
    (S.sys.restrictCompatible (S.q, S.k) S.joins).ideal S.here (S.includeOld w) =
    (S.sys.restrictCompatible (S.q, S.k) S.joins).ideal S.here (S.includeOld w') := by
  let F := S.sys.restrictCompatible (S.q, S.k) S.joins
  have hd (t : Set.Iic (S.q, S.k)) (a : S.here ≤ t) :
      F.Descends (S.includeOld w) a ↔ F.Descends (S.includeOld w') a := by
    rw [F.descends_iff, F.descends_iff, S.mem_cone a, S.mem_cone a,
      S.old_test w t.property.1 t.val.2, S.old_test w' t.property.1 t.val.2]
    exact he t.val.2 a.2 t.property.2
  ext t
  constructor
  · rintro ⟨r, hr, ht, hw⟩
    exact ⟨r, hr, ht, (hd r hr).mp hw⟩
  · rintro ⟨r, hr, ht, hw⟩
    exact ⟨r, hr, ht, (hd r hr).mpr hw⟩

end Copying.Stage

namespace CopySide

attribute [local instance] ordD ordE actionK

variable {K : Type u} {X : Type x} [AddCommGroup K] [AddAction K X]
    (s : CopySide K X)

/-- Each old point has exactly one representative at the old-marker position.
Existence is the definition of passing the replacement test, and uniqueness
comes from the injective local inclusion. -/
noncomputable def oldRep (x : s.Old) : s.Z (s.stage.p, s.stage.h) :=
  ((s.stage.old_iff (s.present x.val)).mp x.property).choose

theorem include_oldRep (x : s.Old) :
    s.stage.includeOld (s.oldRep x) = (s.present x.val).val :=
  ((s.stage.old_iff (s.present x.val)).mp x.property).choose_spec

theorem oldRep_injective : Function.Injective s.oldRep := by
  intro a b he
  apply Subtype.ext
  apply s.present.injective
  apply Subtype.ext
  rw [← s.include_oldRep, ← s.include_oldRep, he]

variable {H : Type y} [AddCommGroup H] [AddAction H (s.Z (s.stage.p, s.stage.h))]

/-- The index-only tests on the old-marker chart. -/
def Preserves (H : Type y) [AddCommGroup H] [AddAction H (s.Z (s.stage.p, s.stage.h))] : Prop :=
  ∀ (g : H) (w : s.Z (s.stage.p, s.stage.h)) b, s.stage.h ≤ b → b ≤ s.stage.k →
    ((s.stage.p,b) ∈ s.stage.sys.ideal (s.stage.p, s.stage.h) (g +ᵥ w) ↔
     (s.stage.p,b) ∈ s.stage.sys.ideal (s.stage.p, s.stage.h) w)

/-- The local rotation of a representative represents an old point in the
same canonical fibre. -/
theorem old_exists (hp : s.Preserves H) (g : H) (x : s.Old) :
    ∃ y : s.Old, s.oldRep y = g +ᵥ s.oldRep x := by
  let w := g +ᵥ s.oldRep x
  have hi := s.stage.old_ideal_eq (hp g (s.oldRep x))
  rw [s.include_oldRep] at hi
  let z : s.stage.Fibre := ⟨s.stage.includeOld w, hi.trans (s.present x.val).property⟩
  obtain ⟨u, hu⟩ := s.present.surjective z
  have hzu : s.stage.includeOld w = (s.present u).val := congrArg Subtype.val hu.symm
  let y : s.Old := ⟨u, (s.stage.old_iff _).mpr ⟨w, hzu⟩⟩
  exact ⟨y, s.stage.includeOld_injective ((s.include_oldRep y).trans hzu.symm)⟩

/-- The induced action at the fixed generic. -/
@[instance_reducible] noncomputable def induced (hp : s.Preserves H) : AddAction H s.Old :=
  let _ : VAdd H s.Old := ⟨fun g x => (s.old_exists hp g x).choose⟩
  Function.Injective.addAction s.oldRep s.oldRep_injective
    (fun g x => (s.old_exists hp g x).choose_spec)

theorem oldRep_move (hp : s.Preserves H) (g : H) (x : s.Old) :
    let _ := s.induced hp
    s.oldRep (g +ᵥ x) = g +ᵥ s.oldRep x :=
  (s.old_exists hp g x).choose_spec

end CopySide

namespace ReplacementData

open Support

attribute [local instance] CopySide.ordD CopySide.ordE CopySide.actionK

universe g l b

variable {I : Type u} {h : I → ℕ} {J : Set I} {m : ℕ} {X : Type x}
    [AddAction (rotationGroup h J m) X]
    (indices : CopySide.{u,x,d,e,z,a,g,l,b} (rotationGroup h J m) X)
    (markers : CopySide.{u,x,e,d,z,a,g,l,b} (rotationGroup h J m) X)

/-- Construct the replacement data from the old-marker chart. Passing the
index test must give the weakening to the index root in the marker chart.
The action compatibility is required on local representatives only. -/
noncomputable def ofLocal
    (bound : ℕ) (bounded : ∀ i ∈ J, h i ≤ bound)
    (unchanged : markers.KeepsRotations)
    (proper : markers.stage.ideal ≠ Set.univ)
    (index : ∀ x : X, ¬indices.Missing x →
      (markers.stage.r, markers.stage.k) ∈
        markers.stage.sys.ideal (markers.stage.r, markers.stage.h) (markers.present x).val)
    (n : ℕ) (level : markers.D → ℕ)
    (current : level markers.stage.r = m) (root : level markers.stage.q = n + 1)
    (minimal : ∀ u (hu : u ≤ markers.stage.q), markers.stage.r ≤ u →
      (⟨(u, markers.stage.h), hu, markers.stage.hk⟩ :
        Set.Iic (markers.stage.q, markers.stage.k)) ∈ markers.stage.ideal →
        level u = level markers.stage.r)
    [AddAction (rotationGroup h J n) (markers.Z (markers.stage.p, markers.stage.h))]
    (hp : markers.Preserves (rotationGroup h J n))
    (compatible : ∀ (g : rotationGroup h J m) (a : rotationGroup h J n), g.val = a.val →
      ∀ (w : markers.Z (markers.stage.p, markers.stage.h)) x,
        markers.stage.includeOld w = (markers.present x).val →
        markers.stage.includeOld (a +ᵥ w) = (markers.present (g +ᵥ x)).val) :
    ReplacementData.{u,x,d,e,z,a,g,l,b} h J m X where
  bound := bound
  bounded := bounded
  indices := indices
  markers := markers
  unchanged := unchanged
  proper x := or_iff_not_imp_left.mpr fun hi hs =>
    markers.stage.no_other (x := markers.present x) proper (fun hm => hm hs) (index x hi)
  n := n
  level := by
    rintro ⟨x⟩
    exact current.symm.trans ((markers.stage.marker_level x.property level minimal).trans root)
  oldAction := markers.induced hp
  compat := by
    intro g a ha y
    apply markers.present.injective
    apply Subtype.ext
    rw [← markers.include_oldRep, markers.oldRep_move hp a y]
    exact compatible g a ha _ _ (markers.include_oldRep y)

end ReplacementData
end Halving
