/- Paper reference: Halving-and-doubling.latex, §4.
This auxiliary bounded-support system proves consistency of a single matched non-doubling
witness, not universal halving. -/

import Halving.Cycles
import Halving.Consistency

/-!
# An explicit symmetric system with a matched set that does not double

For the obstruction in Section 4, the diagram coordinate only needs to
cover prescribed bounded sets of markers and allow separated placements.
Here the diagrams are just those bounded sets, ordered by reverse inclusion.
The union of two conditions always works. This auxiliary construction
proves the single-witness statement. It makes no assertion that every
infinite set in this system has a matching.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Forcing
open scoped Cardinal

namespace Halving.Cycles.Example

noncomputable section
universe u

section Geometry

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ}

/-- An auxiliary marker diagram, sufficient for the negative argument. -/
@[ext] structure Diagram (t : J → ℕ) where
  labels : Set J
  small : #labels ≤ ℵ₁
  bounded : ∃ n, ∀ s ∈ labels, t s ≤ n

namespace Diagram

instance : PartialOrder (Diagram t) :=
  PartialOrder.lift (fun r => OrderDual.toDual r.labels)
    (fun _ _ e => Diagram.ext (OrderDual.toDual.injective e))

instance : OrderTop (Diagram t) where
  top := ⟨∅, by simp, 0, by simp⟩
  le_top _ := Set.empty_subset _

def merge (r s : Diagram t) : Diagram t where
  labels := r.labels ∪ s.labels
  small := Locality.small_union r.small s.small
  bounded := by
    obtain ⟨m, hm⟩ := r.bounded
    obtain ⟨n, hn⟩ := s.bounded
    refine ⟨max m n, ?_⟩
    rintro x (hx | hx)
    · exact (hm x hx).trans (le_max_left _ _)
    · exact (hn x hx).trans (le_max_right _ _)

def move (g : Motion h t) (r : Diagram t) : Diagram t where
  labels := g.permS '' r.labels
  small := Cardinal.mk_image_le.trans r.small
  bounded := by
    obtain ⟨n, hn⟩ := r.bounded
    refine ⟨n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (g.levelS s).trans_le (hn s hs)

def action (h : I → ℕ) (t : J → ℕ) : Motion h t →* (Diagram t ≃o Diagram t) where
  toFun g := {
    toFun := move g
    invFun := move g⁻¹
    left_inv := fun r => Diagram.ext (g.permS.symm_image_image r.labels)
    right_inv := fun r => Diagram.ext (g.permS.image_symm_image r.labels)
    map_rel_iff' := fun {_ _} => Set.image_subset_image_iff g.permS.injective }
  map_one' := by
    apply OrderIso.ext
    funext r
    apply Diagram.ext
    exact Set.image_id _
  map_mul' g k := by
    apply OrderIso.ext
    funext r
    exact Diagram.ext (Set.image_image g.permS k.permS r.labels).symm

/-- The cover and compatibility requirements hold without a separate
amalgamation hypothesis. -/
def geometry (h : I → ℕ) (t : J → ℕ) : MarkerGeometry (action h t) where
  labels := Diagram.labels
  small := Diagram.small
  bounded := Diagram.bounded
  cover a ha hb p := ⟨p.merge ⟨a, ha, hb⟩, Set.subset_union_left, Set.subset_union_right⟩
  amalgamate r _ _ g _ _ _ := ⟨r.merge (move g r), Set.subset_union_left, Set.subset_union_right⟩

end Diagram
end Geometry

/-- The two sorts of labels are disjoint copies of the same pools. -/
abbrev Pool : Type := (ℵ_ 2).out
abbrev Label := ℕ × Pool
abbrev Bit : Type := (ℵ₁).out

def height (l : Label) : ℕ := l.1 + 1

theorem large : LargeLevels height := by
  intro x
  let f : Pool → {y : Label // height y = height x} := fun p => ⟨(x.1, p), rfl⟩
  have hf : Function.Injective f := fun _ _ e =>
    congrArg (fun i : {y : Label // height y = height x} => i.val.2) e
  have he : ℵ₁ < #Pool := by rw [Cardinal.mk_out]; simp
  exact he.trans_le (Cardinal.mk_le_of_injective hf)

theorem many (i : Label) : ¬Set.Countable {s | height s = height i} := by
  intro hc
  exact (large i).not_ge
    ((Cardinal.mk_le_aleph0_iff.mpr hc).trans Cardinal.aleph0_lt_aleph_one.le)

private theorem pool_nonempty : Nonempty Pool := by
  apply Cardinal.mk_ne_zero_iff.mp
  rw [Cardinal.mk_out]
  exact ((Cardinal.aleph0_lt_aleph.mpr (by simp : (0 : Ordinal.{0}) < 2)).trans'
    Cardinal.aleph0_pos).ne'

def marker : Label := (0, Classical.choice pool_nonempty)

theorem unbounded (n : ℕ) : ∃ i, n < height i := ⟨(n, marker.2), Nat.lt_succ_self n⟩

local instance : Uncountable Bit := by
  constructor
  intro hc
  have hb := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_out] at hb
  exact Cardinal.aleph0_lt_aleph_one.not_ge hb

/-- The full order action, with the support filter of Section 3. -/
abbrev M := system (Motion.sumProductAction Bit (Diagram.action height height))

/-- A concrete family of hereditarily symmetric names, with no locality or
symmetry assumptions left to discharge. -/
def witness : Coordinates M := sumCoordinates Bit (Diagram.action height height) many

/-- The labels in this concrete system are subsets of the checked ground ω₁. -/
theorem labels_below_omegaOne (l : Label ⊕ Label) :
    M.Forces ![witness.label l, SymmetricSystem.Name.check (Ordinal.omega 1).toZFSet] ⊤
      (SetLanguage.subset 0 1) :=
  forces_label_subset_omegaOne Bit (Diagram.action height height) many (Cardinal.mk_out _) l

def graph : M.Name := (witness.edges marker).graph

theorem forces_infinite : M.Forces ![witness.carrier] ⊤ Halving.infiniteSet :=
  witness.names.forces_infinite unbounded ⊤

theorem forces_matching : M.Forces ![witness.carrier, graph] ⊤ Halving.matching :=
  witness.forces_marker (fun i => Nat.succ_pos i.1) (s := marker) rfl

theorem rotation_test : witness.names.RotationTest ⊤ :=
  (Diagram.geometry height height).test Bit large unbounded many

/-- No condition forces two disjoint injective self-maps of this carrier. -/
theorem no_two_copies (p : SumData height height Bit × Diagram height) (f g : M.Name) :
    ¬M.Forces ![witness.carrier, f, g] p Halving.twoCopies := by
  intro hfg
  exact witness.names.no_embeddings rotation_test le_top _ (embeddings_of_forces hfg)

theorem forces_neg : M.Forces Fin.elim0 ⊤ Halving.universalDoubling.neg :=
  (Diagram.geometry height height).forces_neg Bit large unbounded many

/-- The same set is infinite, admits an oriented matching, and has no
two disjoint injective self-maps. -/
def oneWitness : Sentence :=
  .ex (.conj Halving.infiniteSet
    (.conj (.ex Halving.matching) (.neg (.ex (.ex Halving.twoCopies)))))

theorem forces_oneWitness : M.Forces Fin.elim0 ⊤ oneWitness := by
  rw [SymmetricSystem.Forces, oneWitness, M.atomic.forceFormula_ex]
  intro p hp
  refine ⟨p, le_rfl, witness.carrier, ?_⟩
  have hX : Fin.snoc (Fin.elim0 : Fin 0 → M.Name) witness.carrier = ![witness.carrier] := by
    funext i
    fin_cases i
    rfl
  rw [hX, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_conj, M.atomic.forceFormula_ex,
    M.atomic.forceFormula_neg M.atomic_regular]
  refine ⟨M.atomic.forceFormula_mono hp forces_infinite, ?_, ?_⟩
  · intro q _
    refine ⟨q, le_rfl, graph, ?_⟩
    have e : Fin.snoc ![witness.carrier] graph = ![witness.carrier, graph] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact M.atomic.forceFormula_mono le_top forces_matching
  · intro q _ he
    obtain ⟨r, _, f, hf⟩ := (M.atomic.forceFormula_ex _ _ _).mp he q le_rfl
    obtain ⟨s, _, g, hg⟩ := (M.atomic.forceFormula_ex _ _ _).mp hf r le_rfl
    have e : Fin.snoc (Fin.snoc ![witness.carrier] f) g = ![witness.carrier, f, g] := by
      funext i
      fin_cases i <;> rfl
    rw [e] at hg
    exact no_two_copies s f g hg

/-- An unconditional syntactic consistency result for a single witness.
There is no universal halving assertion in this theory. -/
theorem consistent_oneWitness : Consistent (SetLanguage.ZF ∪ {oneWitness}) := by
  apply M.consistent_of_forces ⊤
  rintro φ (hφ | rfl)
  · exact M.forces_ZF ⊤ φ hφ
  · exact forces_oneWitness

end
end Halving.Cycles.Example
