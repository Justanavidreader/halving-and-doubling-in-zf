/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Successful placements produce distinct rotation orbits in the same exact fibre. -/

import Halving.CopyingGeometry
import Halving.CopyingHits
import Halving.OrbitsBasic

/-!
# Copying on one side (Section 6)

We work with the local sets and the two orders of subdiagrams in one
fixed presentation. A successful ground witness gives three tests on the
placed representative. The theorem below constructs points of the same
exact fibre and separates their orbits. It uses no presumed supply of
distinct points or of equistabilized orbits.
-/

namespace Halving.Copying

open AddAction

universe u v w z g k l b c

variable {D : Type u} [PartialOrder D] {E : Type v} [PartialOrder E]
  {X : D × E → Type z} {A : Type w}

/-- The two orders, with the side being copied written first. In the
paper the common subdiagram of the copies is the position (p,h). -/
structure Stage (X : D × E → Type z) (A : Type w) where
  sys : LocalSystem (D × E) X
  r : D
  q : D
  p : D
  h : E
  k : E
  hk : h ≤ k
  joins : ∀ {r s t : D × E}, r ≤ s → r ≤ t → s ≤ (q,k) → t ≤ (q,k) →
      ∃ u, IsLUB ({s,t} : Set (D × E)) u
  accepted : Set D
  pos : A → D
  layout : Layout r q p accepted pos
  ideal : Set (Set.Iic (q,k))

namespace Stage

variable (S : Stage X A)

/-- Only the original representatives are restricted to the smaller cone. -/
abbrev Fibre := (S.sys.restrictCompatible (S.q,S.k) S.joins).Fibre S.ideal
  ⟨(S.r,S.h), S.layout.rq, S.hk⟩

abbrev Local (i : A) := X (S.pos i,S.h)

abbrev includeCopy (i : A) (y : S.Local i) : X (S.r,S.h) := S.layout.incl S.sys i y

/-- The replacement test at the root, evaluated before any placement. -/
def Missing (x : S.Fibre) : Prop := (S.p,S.h) ∉ S.sys.ideal (S.r,S.h) x.val

/-- The side for which the diagram insertion has been requested. -/
def Profile (x : S.Fibre) : Prop :=
  ∀ a, S.r ≤ a → a ≤ S.q → ((a,S.h) ∈ S.sys.ideal (S.r,S.h) x.val ↔ a ∈ S.accepted)

variable {K : Type k} [AddCommGroup K] [AddAction K S.Fibre]
  {G : Type g} [AddCommGroup G] [AddAction G (X (S.r,S.h))]

/-- G is the rotation group of the chosen diagram. At a placed copy,
the G-action is written in the coordinates before the placement.
Restricting a K-rotation to the copy and pulling back gives 'pull'.
On marker copies this does not change its action on the exact fibre.
Only the indicated intertwining equalities are needed. -/
structure Rotations (G : Type g) (K : Type k) [AddCommGroup G] [AddCommGroup K]
    [AddAction K S.Fibre] [AddAction G (X (S.r,S.h))] where
  project : G → K
  pull : A → K → G
  act : ∀ i, G → S.Local i → S.Local i
  original : ∀ (g : G) (x : S.Fibre), g +ᵥ x.val = (project g +ᵥ x).val
  placed : ∀ i (y : S.Local i) (z : S.Fibre), z.val = S.includeCopy i y →
    ∀ k : K, (k +ᵥ z).val = S.includeCopy i (act i (pull i k) y)

variable {S} (R : S.Rotations G K)

/-- What the single local witness asserts after being moved. The equality
of root tests is expressed in the two local tables, before inclusion.
The last clause concerns the whole original local group G, not just K. -/
structure Tests (x : S.Fibre) (i : A) (y : S.Local i) : Prop where
  root : (S.p,S.h) ∈ S.sys.ideal (S.pos i,S.h) y ↔
         (S.p,S.h) ∈ S.sys.ideal (S.r,S.h) x.val
  unchanged : ∀ b, S.h ≤ b → b ≤ S.k →
    ((S.pos i,b) ∈ S.sys.ideal (S.pos i,S.h) y ↔ (S.r,b) ∈ S.sys.ideal (S.r,S.h) x.val)
  rotations : ∀ g : G, R.act i g y = y ↔ g +ᵥ x.val = x.val

namespace Tests

variable {R} {x : S.Fibre} {i : A} {y : S.Local i} (t : Tests R x i y)

/-- A hit gives an actual element of the restricted fibre. -/
def point (hx : S.Missing x) (hu : S.Profile x) : S.Fibre :=
  ⟨S.includeCopy i y, (S.layout.same_ideal S.joins S.hk hu
    (i := i) (y := y) ⟨fun h ↦ hx (t.root.mp h), t.unchanged⟩).trans x.property⟩

/-- Comparison of stabilizers before and after inclusion. -/
theorem fixes_iff (hx : S.Missing x) (hu : S.Profile x) (k : K) :
    k +ᵥ t.point hx hu = t.point hx hu ↔ R.project (R.pull i k) +ᵥ x = x := by
  rw [Subtype.ext_iff, R.placed i y (t.point hx hu) rfl, Subtype.ext_iff,
      ← R.original]
  change S.includeCopy i (R.act i (R.pull i k) y) = S.includeCopy i y ↔ _
  unfold includeCopy Layout.incl
  rw [S.sys.inj _ |>.eq_iff]
  exact t.rotations _

/-- Marker copies commute with the kept rotations. On the index side a
fixed point remains fixed for the whole group, including off-copy rotations. -/
theorem same_stabilizer (hx : S.Missing x) (hu : S.Profile x)
    (case_ok : (∀ k, R.project (R.pull i k) = k) ∨ stabilizer K x = ⊤) :
    stabilizer K (t.point hx hu) = stabilizer K x := by
  ext k
  rw [mem_stabilizer_iff, t.fixes_iff]
  rcases case_ok with mark | fixed
  · rw [mark, mem_stabilizer_iff]
  · rw [← mem_stabilizer_iff, fixed]
    exact iff_of_true trivial trivial

variable {C : Type c} (code : OrbitCode K S.Fibre C)

/-- Equality after an arbitrary K-rotation is already forbidden by the
intersection of the two placed diagrams. -/
theorem different {j : A} {y' : S.Local j} (t' : Tests R x j y')
    (hx : S.Missing x) (hu : S.Profile x) (hne : i ≠ j) :
    code.point (t.point hx hu) ≠ code.point (t'.point hx hu) := by
  intro e
  obtain ⟨k, he⟩ := (code.point_eq_iff _ _).mp e
  have he' := congrArg Subtype.val he
  rw [R.placed i y _ rfl] at he'
  exact S.layout.disjoint_at_copy (F := S.sys) hne (y := y')
    (fun h ↦ hx (t'.root.mp h)) _ he'

end Tests

variable {ι : Type l} {Val : ι → Type b}

/-- The forcing inputs to copying. 'ground' can be any collection of
ground sets that contains the countably many displayed requirements.
Genericity is explicitly restricted to this collection. -/
structure Witnesses (F : HitFilter Val) (x : S.Fibre) where
  rootCoords : Set ι
  root : PartialAssignment Val
  copies : A → PartialAssignment Val
  independent : Independent rootCoords root copies
  ground : Set (Set (PartialAssignment Val))
  requirements : ∀ n, hitSet root copies n ∈ ground
  generic : ∀ D ∈ ground, (∀ p, ∃ q, q ≤ p ∧ q ∈ D) →
    ∃ q : PartialAssignment Val, q ∈ F ∧ q ∈ D
  has_root : root ∈ F
  test : ∀ i, copies i ∈ F → ∃ y, Tests R x i y

namespace Witnesses

variable {R} {F : HitFilter Val} {x : S.Fibre} (W : Witnesses R F x)

theorem meets [Uncountable A] : Meets F W.root W.copies :=
  fun n ↦ W.generic _ (W.requirements n) (W.independent.dense n)

theorem hits [Uncountable A] : Set.Infinite {i | W.copies i ∈ F} :=
  W.meets.infinite W.has_root

end Witnesses

/-- Bundle the domains of Cohen conditions and the filter for use with a
common presentation of the canonical fibre. -/
structure Supply (x : S.Fibre) where
  Index : Type l
  Value : Index → Type b
  filter : HitFilter Value
  witnesses : Witnesses R filter x

variable [Uncountable A] {C : Type c} (code : OrbitCode K S.Fibre C)
    {F : HitFilter Val} {x : S.Fibre}

/-- The copying lemma. The first conclusion is unconditional on the kind
of coordinate. The second holds on the marker side or for a fixed point.
The original missing test is used at every successful placement. -/
theorem copying (hx : S.Missing x) (hu : S.Profile x) (W : Witnesses R F x) :
    (Set.range code.point).Infinite ∧
    ((∀ i k, R.project (R.pull i k) = k) ∨ stabilizer K x = ⊤ →
      (code.fibre x).Infinite) := by
  let T := {i | W.copies i ∈ F}
  have : Infinite T := W.hits.to_subtype
  have placed (i : T) := W.test i.val i.property
  choose y test using placed
  let points (i : T) := (test i).point hx hu
  let f (i : T) := code.point (points i)
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    exact (test i).different code (test j) hx hu hne he
  refine ⟨Set.infinite_of_injective_forall_mem hf (fun i ↦ ⟨points i, rfl⟩), ?_⟩
  intro h
  apply Set.infinite_of_injective_forall_mem hf
  intro i
  exact ⟨points i, rfl, (test i).same_stabilizer hx hu (h.imp_left (fun h ↦ h i.val))⟩

theorem copyingOfSupply (hx : S.Missing x) (hu : S.Profile x) (W : Supply R x) :
    (Set.range code.point).Infinite ∧
    ((∀ i k, R.project (R.pull i k) = k) ∨ stabilizer K x = ⊤ →
      (code.fibre x).Infinite) :=
  copying R code hx hu W.witnesses

/-- If finite multiplicity is at issue, the marker replacement cannot fail. -/
theorem marker (hmarker : ∀ i k, R.project (R.pull i k) = k)
    (hx : S.Missing x) (hu : S.Profile x) (W : Witnesses R F x) :
    (code.fibre x).Infinite :=
  (copying R code hx hu W).2 (Or.inl hmarker)

/-- A fixed point contributes infinite multiplicity on either side. -/
theorem fixed (hfixed : stabilizer K x = ⊤)
    (hx : S.Missing x) (hu : S.Profile x) (W : Witnesses R F x) :
    (code.fibre x).Infinite :=
  (copying R code hx hu W).2 (Or.inr hfixed)

end Stage

/-- When both replacements are possible, the whole element is already
represented at the pair of old coordinates. -/
theorem both_replacements (F : LocalSystem (D × E) X)
    {r p : D} {h k : E} (x : X (r,h))
    (first : (p,h) ∈ F.ideal (r,h) x) (second : (r,k) ∈ F.ideal (r,h) x) :
    (p,k) ∈ F.ideal (r,h) x :=
  (factors F x p k).mpr ⟨first,second⟩

end Halving.Copying
