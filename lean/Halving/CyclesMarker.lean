/- Paper reference: Halving-and-doubling.latex, §4.
A decided incidence value activates an edge of the marker matching. -/

import Halving.CyclesNames
import Halving.Graph
import Halving.Support

/-!
# The marker matching as an internal set graph

Each trigger in the graph is the assignment of a single residue. For
coherence at a condition, fill the unspecified entries with zero. Every
edge already active agrees with the same numerical matching in that
completion. For coverage we first decide the one relevant entry.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Forcing

namespace Halving.Cycles.Coordinates

noncomputable section
universe u

variable {I J P : Type u} {h : I → ℕ} {t : J → ℕ} [PartialOrder P] [OrderTop P]
  {S : SymmetricSystem.{u} P (Motion h t)} (D : Coordinates S)

/-- Exactly the motions fixing one marker. There are no rotation exceptions. -/
abbrev markerGroup (h : I → ℕ) (t : J → ℕ) (s : J) := fixOn h t {.inr s} ∅

theorem mem_markerGroup (g : Motion h t) (s : J) :
    g ∈ markerGroup h t s ↔ g.permS s = s := by
  constructor
  · intro hg
    exact Sum.inr.inj (hg.1 _ rfl)
  · intro e
    constructor
    · rintro _ rfl
      exact congrArg Sum.inr e
    · exact fun _ hx => hx.elim

include D in
theorem markerGroup_open (s : J) : markerGroup h t s ∈ S.filter := by
  apply S.normal.2.1 _ _ (D.label (.inr s)).hs.symmetric
  intro g hg
  have he : g • D.label (.inr s) = D.label (.inr s) :=
    Subtype.ext (MulAction.mem_stabilizer_iff.mp hg)
  rw [D.label_move] at he
  apply (mem_markerGroup g s).mpr
  exact Sum.inr.inj (D.label_distinct ⊤ _ _ (he ▸ S.atomic.eq_refl ⊤ _))

omit [OrderTop P] in
theorem hits_fixed {g : Motion h t} {s : J} (hg : g ∈ markerGroup h t s)
    (x : Point h) (p : P) : D.Hits (g • x) s (S.move g p) ↔ D.Hits x s p := by
  simpa only [(mem_markerGroup g s).mp hg] using D.hits_move g x s p

theorem permutesMarks (s : J) (g : Motion h t) (hg : g ∈ markerGroup h t s)
    (x : Point h) (p : P) (hx : D.Hits x s p) :
    ∃ y, D.point y = g • D.point x ∧ D.Hits y s (S.move g p) :=
  ⟨g • x, (D.smul_point g x).symm, (D.hits_fixed hg x p).mpr hx⟩

/-- The marked subset exists at all marker levels. -/
def marks (s : J) : S.Name :=
  S.collect D.point (fun x p => D.Hits x s p) (markerGroup h t s)
    (D.markerGroup_open s) (D.permutesMarks s)

theorem marks_fixed {g : Motion h t} {s : J} (hg : g.permS s = s) :
    g • D.marks s = D.marks s :=
  Subtype.ext (S.collectName_fixed D.point (fun x p => D.Hits x s p)
    _ (D.permutesMarks s) g ((mem_markerGroup g s).mpr hg))

/-- One activated successor edge per condition satisfying the marker test. -/
def edges (s : J) : EdgeFamily S where
  Index := {a : Point h × P // D.Hits a.1 s a.2}
  left a := D.point a.val.1
  right a := D.point (next a.val.1)
  cond a := a.val.2
  support := markerGroup h t s
  small := D.markerGroup_open s
  move := by
    rintro g hg ⟨⟨x, p⟩, hx⟩
    refine ⟨⟨(g • x, S.move g p), (D.hits_fixed hg x p).mpr hx⟩,
      (D.smul_point g x).symm, ?_, rfl⟩
    exact (congrArg D.point (next_move g x)).trans (D.smul_point g (next x)).symm

theorem graph_fixed {g : Motion h t} {s : J} (hg : g.permS s = s) :
    g • (D.edges s).graph = (D.edges s).graph :=
  (D.edges s).graph_fixed _ ((mem_markerGroup g s).mpr hg)

/-- This table is used for the verification at one condition only. -/
def completion (p : P) : Table h t := fun i s => (D.read p i s).getD 0

omit [OrderTop P] in
theorem marked_of_hits {p : P} {s : J} {x : Point h} (he : D.Hits x s p) :
    Marked (D.completion p) s x := by
  unfold Hits at he
  simp only [Marked, completion, he, Option.getD_some]

omit [OrderTop P] in
theorem hits_of_marked {p : P} {s : J} {x : Point h} {k : Entry h t x.1 s}
    (hk : D.read p x.1 s = some k) (he : Marked (D.completion p) s x) :
    D.Hits x s p := by
  unfold Hits
  rw [he, completion, hk, Option.getD_some]

theorem active_of_hits {p : P} {s : J} {x : Point h} {a b : S.Name}
    (hx : D.Hits x s p) (ha : S.atomic.EqF p a (D.point x))
    (hb : S.atomic.EqF p b (D.point (next x))) : (D.edges s).Active p a b :=
  ⟨⟨(x, p), hx⟩, le_rfl, ha, hb⟩

theorem active_witness {p : P} {s : J} {a b : S.Name} (he : (D.edges s).Active p a b) :
    ∃ x y, Edge (D.completion p) s x y ∧
      S.atomic.EqF p a (D.point x) ∧ S.atomic.EqF p b (D.point y) := by
  obtain ⟨m, hm, ha, hb⟩ := he
  exact ⟨m.val.1, next m.val.1, ⟨D.marked_of_hits (D.hits_mono hm m.property), rfl⟩, ha, hb⟩

theorem neighbours_witness {p : P} {s : J} {a b : S.Name}
    (he : (D.edges s).Neighbours p a b) :
    ∃ x y, (Edge (D.completion p) s x y ∨ Edge (D.completion p) s y x) ∧
      S.atomic.EqF p a (D.point x) ∧ S.atomic.EqF p b (D.point y) := by
  rcases he with he | he
  · obtain ⟨x, y, hxy, ha, hb⟩ := D.active_witness he
    exact ⟨x, y, Or.inl hxy, ha, hb⟩
  · obtain ⟨y, x, hyx, hb, ha⟩ := D.active_witness he
    exact ⟨x, y, Or.inr hyx, ha, hb⟩

theorem coord_unique {p : P} {a : S.Name} {x y : Point h}
    (hx : S.atomic.EqF p a (D.point x)) (hy : S.atomic.EqF p a (D.point y)) : x = y :=
  D.point_distinct p x y (S.atomic.eq_trans (S.atomic.eq_symm hx) hy)

/-- Cover, orientation, and uniqueness for the literal activated edges. -/
theorem edges_coherent (pos : ∀ i, 0 < h i) {s : J} (hs : t s = 1) :
    (D.edges s).Coherent ⊤ D.carrier where
  cover := by
    intro a p _ hm
    obtain ⟨q, hq, x, hx⟩ := D.exhaustive p a hm
    obtain ⟨r, hr, k, hk⟩ := D.decide q x.1 s
    have ha := S.atomic.eq_mono hr hx
    refine ⟨r, hr.trans hq, ?_⟩
    by_cases hm : Marked (D.completion r) s x
    · exact ⟨D.point (next x), D.point_mem r _, Or.inl
        (D.active_of_hits (D.hits_of_marked hk hm) ha (S.atomic.eq_refl r _))⟩
    · have hp : Marked (D.completion r) s (prev x) := by
        by_contra hn
        exact hm (by simpa only [next_prev] using
          (marked_next_iff (D.completion r) pos hs (prev x)).mpr hn)
      refine ⟨D.point (prev x), D.point_mem r _, Or.inr
        (D.active_of_hits (D.hits_of_marked (x := prev x) hk hp) (S.atomic.eq_refl r _) ?_)⟩
      rwa [next_prev]
  directed := by
    intro p _ a b hab hba
    obtain ⟨x, y, hxy, hx, hy⟩ := D.active_witness hab
    obtain ⟨v, u, hvu, hv, hu⟩ := D.active_witness hba
    obtain rfl := D.coord_unique hx hu
    obtain rfl := D.coord_unique hy hv
    exact (edge_matching (D.completion p) pos hs).asymm hxy hvu
  single := by
    intro p _ a b c hab hac
    obtain ⟨x, y, hxy, hx, hy⟩ := D.neighbours_witness hab
    obtain ⟨u, z, huz, hu, hz⟩ := D.neighbours_witness hac
    obtain rfl := D.coord_unique hx hu
    obtain rfl := ((edge_matching (D.completion p) pos hs).unique x).unique hxy huz
    exact S.atomic.eq_trans hy (S.atomic.eq_symm hz)

/-- A single level-one marker yields an internal oriented matching on the witness. -/
theorem forces_marker (pos : ∀ i, 0 < h i) {s : J} (hs : t s = 1) :
    S.Forces ![D.carrier, (D.edges s).graph] ⊤ Halving.matching :=
  (D.edges s).forces_graph (D.edges_coherent pos hs)

end
end Halving.Cycles.Coordinates
