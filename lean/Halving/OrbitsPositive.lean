/- Paper reference: Halving-and-doubling.latex, §7.
Rotation and copying hypotheses yield matchings without assuming orbit orders as input. -/

import Halving.OrbitsPresentation

/-!
# From local representations to compatible oriented matchings

The theorem `RotationTables.matching` uses the representation and intersection
laws of the local system, the per-ideal marker and copying data, a bound on
levels at the maximal ideal and infinitude there. A matching or an ordering
of the orbit sets is never an input. The transport theorem uses the same
ground orders at both presentations.
-/

namespace Halving

open Support

universe u v w x p d d1 e z a g l b

variable {I : Type u} {h : I → ℕ} {N : Type v} [AddAction (Rotation h) N]
    {D : Type w} [PartialOrder D] {X : D → Type x}

/-- Only inhabited fibres need a cofinal chain and diagonal code data.
`N` is the common type of names in the reference presentations. -/
structure RotationTables (h : I → ℕ) (N : Type v) [AddAction (Rotation h) N]
    (F : LocalSystem D X) where
  level : Set D → ℕ
  sites : Set D → ℕ → Set I
  frame : ∀ B : Set D, Nonempty (F.CanonicalFibre B) →
    FibrePresentation.{u,v,max w x,p,d} h N (level B) (sites B) (F.CanonicalFibre B)

namespace RotationTables

attribute [local instance] FibrePresentation.act

variable {F : LocalSystem D X} (t : RotationTables.{u,v,w,x,p,d} h N F) (ord : GroundOrders h N)

/-- The edge table uses only the current presentations and fixed ground data. -/
def table : F.Table := fun B x y => (t.frame B ⟨x⟩).edge ord x y

/-- The hypotheses for proper ideals, including the witnesses to the three
tests on a successful placement in either coordinate. -/
def Proper : Prop :=
  ∀ B, B ≠ Set.univ → ∀ p : Nonempty (F.CanonicalFibre B),
    Nonempty (ReplacementData.{u,max w x,d1,e,z,a,g,l,b} h (t.frame B p).J
      (t.level B) (F.CanonicalFibre B))

include ord in
/-- When an infinite set is evaluated, some active diagram represents
infinitely many elements. This precedes the new choice of the root. -/
theorem enlarge [OrderTop D] (copies : t.Proper) {G : Set D} (hg : ⊤ ∈ G)
    {A : Type*} [Infinite A] (E : F.Evaluation G A) :
    ∃ r ∈ G, Infinite (X r) := by
  classical
  by_cases missing : ∃ r ∈ G, ∃ x : X r, F.ideal r x ≠ Set.univ
  · obtain ⟨r, hr, y, hy⟩ := missing
    have mem := F.self_mem y
    let e := F.toCanonical mem
    let point := e ⟨y, rfl⟩
    obtain ⟨data⟩ := copies _ hy ⟨point⟩
    let _ := (t.frame _ ⟨point⟩).infinite_at_proper ord data point
    exact ⟨r, hr, Infinite.of_injective (fun x => (e.symm x).val)
      (Subtype.val_injective.comp e.symm.injective)⟩
  · push Not at missing
    have surj : Function.Surjective (E.eval ⊤ hg) := by
      intro y
      obtain ⟨r, hr, x, rfl⟩ := E.cover y
      have ha : (⊤ : D) ∈ F.ideal r x := by rw [missing r hr x]; trivial
      obtain ⟨z, hz⟩ := (F.descends_iff x le_top).mpr ha
      exact ⟨z, (E.coherent hr hg le_top z).symm.trans (congrArg _ hz)⟩
    exact ⟨⊤, hg, Infinite.of_surjective _ surj⟩

/-- Local mathematical input after the enlargement. -/
structure Inputs [OrderTop D] : Prop where
  infinite : Infinite (X ⊤)
  low : ∀ (p : Nonempty (F.CanonicalFibre Set.univ)) i,
    i ∈ (t.frame Set.univ p).J → h i ≤ t.level Set.univ
  proper : t.Proper.{u,v,w,x,p,d,d1,e,z,a,g,l,b}

theorem valid [OrderTop D] (inputs : t.Inputs) :
    ∀ B, IsOrientedMatching (t.table ord B) := by
  intro B
  by_cases p : Nonempty (F.CanonicalFibre B)
  · change IsOrientedMatching ((t.frame B p).edge ord)
    by_cases ht : B = Set.univ
    · subst B
      let _ := inputs.infinite
      let _ := Infinite.of_injective _ F.topCanonical.injective
      exact (t.frame _ p).matching_at_root ord (inputs.low p)
    · obtain ⟨data⟩ := inputs.proper B ht p
      exact (t.frame _ p).matching_at_proper ord data
  · exact ⟨fun x => (p ⟨x⟩).elim, fun x => (p ⟨x⟩).elim⟩

/-- The local edge predicate agrees under every strengthening, and is an
oriented matching separately on every local set. -/
theorem matching [OrderTop D] (inputs : t.Inputs) :
    (∀ r, IsOrientedMatching (F.assembled (t.table ord) r)) ∧
    (∀ {r s} (a : r ≤ s) (x y : X s),
      F.assembled (t.table ord) r (F.incl a x) (F.incl a y) ↔
      F.assembled (t.table ord) s x y) :=
  ⟨F.assembled_matching _ (t.valid ord inputs), fun a x y => F.assembled_incl _ a x y⟩

/-- The oriented matching on the entire evaluated set. -/
theorem evaluated [OrderTop D] (inputs : t.Inputs)
    {G : Set D} {A : Type*} (E : F.Evaluation G A) :
    IsOrientedMatching (E.edge (F.assembled (t.table ord))) :=
  E.assembled_matching _ (t.valid ord inputs)

section ChangeOfPresentation

variable {M : Type*} {M' : Type*} {E : Type*} [PartialOrder E]
    {A : LocalNames D M} {B : LocalNames E M'}
    (s : RotationTables h N A.system) (s' : RotationTables h N B.system)
    (T : A.Transport B)

/-- Compare the individual name and marker data at the transported ideals.
The matching and the diagonal orbit codes are not mentioned in this condition. -/
def Related : Prop :=
  ∀ (J : Set D) (p : Nonempty (A.system.CanonicalFibre J)),
    (s.frame J p).Corresponds (T.canonical J)
      (s'.frame (T.diag '' J) (p.map (T.canonical J)))

theorem covariance (H : Related s s' T) (J : Set D) (x y : A.system.CanonicalFibre J) :
    s.table ord J x y ↔ s'.table ord (T.diag '' J) (T.canonical J x) (T.canonical J y) :=
  (s.frame J ⟨x⟩).edge_iff ord (H J ⟨x⟩) x y

/-- The ordered edge test on the original admissible names is preserved. -/
theorem test_iff (H : Related s s' T) (r : D) (x y : M) :
    A.test (s.table ord) r x y ↔ B.test (s'.table ord) (T.diag r) (T.name x) (T.name y) :=
  T.test_iff _ _ (covariance ord s s' T H) r x y

end ChangeOfPresentation

end RotationTables
end Halving
