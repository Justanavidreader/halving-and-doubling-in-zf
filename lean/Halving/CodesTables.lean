/- Paper reference: Halving-and-doubling.latex, §7.
A fixed well-order selects reference chains uniformly across transported ideals. -/

import Halving.CodesCovariance
import Halving.OrbitsPositive

/-!
# One reference per orbit of ideals

The pool of permitted reference chains is a function of the ideal, independent
of the current generic. A fixed well-order selects the same representative
for transported ideals. The anchor placement, in contrast, can be chosen
separately at each ideal. The covariance theorem allows arbitrary anchors.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v g d w

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}
variable {G : Type g} [Group G] {D : Type d} [PartialOrder D]
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
variable {L : Set I} {R : Layout h t L G D}
variable {A A' : LocalNames D (system r).Name} {B B' : Set D}

/-- Includes both the marker level and the reference chain. -/
abbrev Template (R : Layout h t L G D) := Σ m : ℕ, Reference R m

namespace Layout

variable (R)

/-- The pool of chains which can be placed at this ideal. -/
def pool (B : Set D) : Set (Template R) :=
  {z | Nonempty (R.Place z.2.ideal B)}

theorem pool_eq (k : R.Place B B') : R.pool B = R.pool B' := by
  ext z
  let e := R.rename.relabel z.2.ideal k
  exact ⟨fun hx => hx.map e, fun hx => hx.map e.symm⟩

/-- Countability of the constant-level sections supplies a candidate,
using the identity placement. -/
theorem pool_nonempty_of_levels (nonempty : B.Nonempty)
    (directed : DirectedOn (· ≤ ·) B) (site : D → ℕ) (anti : Antitone site)
    (small : ∀ d ∈ B, (∀ s ∈ B, d ≤ s → site s = site d ∧
      t (R.root s).2 = t (R.root d).2) → {s | s ∈ B ∧ d ≤ s}.Countable) :
    (R.pool B).Nonempty := by
  obtain ⟨c, _, hc⟩ := CofinalChain.of_levels nonempty directed anti R.marker_anti small
  refine ⟨⟨_, B, c, fun j => (hc j).2⟩, ⟨1, ?_⟩⟩
  intro d
  change R.act 1 d ∈ B ↔ d ∈ B
  rw [map_one]
  rfl

/-- The condition needed only on actual canonical fibres. -/
def Covered (A : LocalNames D (system r).Name) :=
  ∀ B, Nonempty (A.system.CanonicalFibre B) → (R.pool B).Nonempty

theorem covered_of_levels (site : D → ℕ) (anti : Antitone site)
    (small : ∀ B, Nonempty (A.system.CanonicalFibre B) → ∀ d ∈ B,
      (∀ s ∈ B, d ≤ s → site s = site d ∧ t (R.root s).2 = t (R.root d).2) →
        {s | s ∈ B ∧ d ≤ s}.Countable) : R.Covered A := by
  rintro B ⟨x⟩
  obtain ⟨ne, _, dir⟩ := A.system.canonical_ideal x
  exact R.pool_nonempty_of_levels ne dir site anti (small B ⟨x⟩)

end Layout

/-- This well-order is fixed independently of the generic. The fallback only
specifies the two numerical fields of `RotationTables` at an unused ideal. -/
structure Library (R : Layout h t L G D) where
  lt : Template R → Template R → Prop
  [well : IsWellOrder _ lt]
  fallback : Template R

namespace Library

theorem exists_library (R : Layout h t L G D) [Nonempty D] : Nonempty (Library R) := by
  obtain ⟨d⟩ := ‹Nonempty D›
  have small : {s | s ∈ ({d} : Set D) ∧ d ≤ s}.Countable :=
    (Set.countable_singleton d).mono fun _ h => h.1
  obtain ⟨c, _⟩ := CofinalChain.of_countable_section (I := {d})
    (by intro x hx y hy; exact ⟨d, rfl, le_of_eq hx, le_of_eq hy⟩) (r := d) rfl small
  have hc (j : ℕ) : c.seq j = d := c.seq_mem j
  exact ⟨{ lt := WellOrderingRel
           well := WellOrderingRel.isWellOrder
           fallback := ⟨t (R.root d).2, {d}, c, fun j => by rw [hc]⟩ }⟩

attribute [local instance] well

variable (b : Library R)

def first (U : Set (Template R)) : Template R := by
  classical
  exact if ok : U.Nonempty then (IsWellOrder.wf (r := b.lt)).min _ ok else b.fallback

theorem first_mem {U : Set (Template R)} (ok : U.Nonempty) : b.first U ∈ U := by
  rw [first, dite_eq_left ok]
  exact (IsWellOrder.wf (r := b.lt)).min_mem U ok

def selected (B : Set D) := b.first (R.pool B)

theorem selected_eq (k : R.Place B B') : b.selected B = b.selected B' := by
  rw [selected, selected, R.pool_eq k]

def anchor (ok : (R.pool B).Nonempty) : R.Place (b.selected B).2.ideal B :=
  Classical.choice (b.first_mem ok)

/-- The selected marker level is the intrinsic minimum of the target ideal. -/
theorem least_marker (ok : (R.pool B).Nonempty) :
    IsLeast ((fun d => t (R.root d).2) '' B) (b.selected B).1 := by
  let c := (b.selected B).2
  let p := b.anchor ok
  have level (j : ℕ) : t (R.root (R.act p.val (c.chain.seq j))).2 = (b.selected B).1 := by
    simp only [R.root_move, Motion.levelS]
    exact c.height _
  refine ⟨⟨_, (p.property _).mpr (c.chain.seq_mem 0), level 0⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨a, rfl⟩ := (R.act p.val).surjective d
  obtain ⟨j, hj⟩ := c.chain.cofinal a ((p.property _).mp hd)
  exact (level j).ge.trans (R.marker_anti ((R.act p.val).monotone hj))

/-- No matching or diagonal code data are inputs. -/
def tables (V : ∀ m, LocalFacts R r m A) (cover : R.Covered A)
    (a : I ⊕ S → Cut → Bool) (ha : Function.Injective a) (f : Table h t) :
    RotationTables h (system r).Name A.system where
  level B := (b.selected B).1
  sites B := (b.selected B).2.W
  frame B occupied := (b.selected B).2.frame (V _) (b.anchor (cover B occupied)) a ha f

/-- Transport across the equality of the chosen templates. -/
private theorem same_template {T : A.Transport A'} (H : Passage R T)
    (V : ∀ m, LocalFacts R r m A) (V' : ∀ m, LocalFacts R r m A')
    {z z' : Template R} (hz : z = z')
    (p : R.Place z.2.ideal B) (p' : R.Place z'.2.ideal (T.diag '' B))
    {a a' : I ⊕ S → Cut → Bool} (ha : Function.Injective a) (ha' : Function.Injective a')
    {f f' : Table h t} (labels : a' = moveLabels H.motion a) (table : f' = moveTable H.motion f) :
    (z.2.frame (V _) p a ha f).Corresponds (T.canonical B) (z'.2.frame (V' _) p' a' ha' f') := by
  subst z'
  exact H.corresponds _ _ _ _ _ _ _ labels table

/-- The change-of-world hypothesis of the simultaneous matching theorem. -/
theorem related {T : A.Transport A'} (H : Passage R T)
    (V : ∀ m, LocalFacts R r m A) (V' : ∀ m, LocalFacts R r m A')
    (cover : R.Covered A) (cover' : R.Covered A')
    {a a' : I ⊕ S → Cut → Bool} (ha : Function.Injective a) (ha' : Function.Injective a')
    {f f' : Table h t} (labels : a' = moveLabels H.motion a) (table : f' = moveTable H.motion f) :
    RotationTables.Related (b.tables V cover a ha f) (b.tables V' cover' a' ha' f') T := by
  intro J p
  exact same_template H V V' (b.selected_eq (H.placement J))
    (b.anchor (cover J p)) (b.anchor (cover' _ (p.map (T.canonical J)))) ha ha' labels table

end Library
end
end Halving.Codes
