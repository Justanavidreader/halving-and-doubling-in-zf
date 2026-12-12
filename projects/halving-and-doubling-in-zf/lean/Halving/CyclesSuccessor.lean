/- Paper reference: Halving-and-doubling.latex, §4.
The invariant successor graph gives a permutation of the cyclic witness. -/

import Halving.CyclesNames
import Halving.Graph

/-!
# The invariant successor permutation

The graph is the unconditional family of ordered pairs of point names.
The proof of totality and surjectivity only needs local presentations of
elements of the carrier.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Forcing

namespace Halving.Cycles.Coordinates

noncomputable section
universe u

variable {I J P : Type u} {h : I → ℕ} {t : J → ℕ} [PartialOrder P] [OrderTop P]
  {S : SymmetricSystem.{u} P (Motion h t)} (D : Coordinates S)

/-- The edge from each point to its successor is always active. -/
def successor : EdgeFamily S where
  Index := Point h
  left := D.point
  right x := D.point (next x)
  cond _ := ⊤
  support := ⊤
  small := S.normal.1
  move g _ x := ⟨g • x, (D.smul_point g x).symm,
    (congrArg D.point (next_move g x)).trans (D.smul_point g (next x)).symm,
    (S.move g).map_top.symm⟩

theorem successor_fixed (g : Motion h t) : g • D.successor.graph = D.successor.graph :=
  D.successor.graph_fixed g (Subgroup.mem_top _)

theorem successor_app {p : P} {x : Point h} {y : S.Name} :
    S.App p D.successor.graph (D.point x) y ↔ S.atomic.EqF p y (D.point (next x)) := by
  constructor
  · intro happ
    apply S.atomic_regular.1
    intro q hq
    obtain ⟨r, hr, i, _, he, hy⟩ := (D.successor.app_graph _ _ _).mp happ q hq
    obtain rfl := D.point_distinct r x i he
    exact ⟨r, hr, hy⟩
  · intro he
    exact D.successor.active_app ⟨x, le_top, S.atomic.eq_refl p _, he⟩

theorem successor_app_coord (p : P) (x y : Point h) :
    S.App p D.successor.graph (D.point x) (D.point y) ↔ y = next x := by
  rw [D.successor_app]
  exact ⟨D.point_distinct p _ _, fun e => e ▸ S.atomic.eq_refl p _⟩

theorem successor_range {p : P} {x y : S.Name} (hxy : S.App p D.successor.graph x y) :
    S.atomic.MemF p y D.carrier := by
  apply S.atomic_regular.2
  intro q hq
  obtain ⟨r, hr, i, _, _, he⟩ := (D.successor.app_graph _ _ _).mp hxy q hq
  exact ⟨r, hr, (S.atomic.mem_congr he (S.atomic.eq_refl r _)).mpr (D.point_mem r (next i))⟩

theorem successor_inj {p : P} {x y z : S.Name}
    (hx : S.App p D.successor.graph x z) (hy : S.App p D.successor.graph y z) :
    S.atomic.EqF p x y := by
  apply S.atomic_regular.1
  intro q hq
  obtain ⟨r, hr, i, _, hi, ei⟩ := (D.successor.app_graph _ _ _).mp hx q hq
  obtain ⟨a, ha, j, _, hj, ej⟩ := (D.successor.app_graph _ _ _).mp hy r (hr.trans hq)
  have he : next i = next j := D.point_distinct a _ _
    (S.atomic.eq_trans (S.atomic.eq_symm (S.atomic.eq_mono ha ei)) ej)
  have hij : i = j := by
    have e := congrArg (prev (h := h)) he
    erw [prev_next, prev_next] at e
    exact e
  subst j
  exact ⟨a, ha.trans hr, S.atomic.eq_trans (S.atomic.eq_mono ha hi) (S.atomic.eq_symm hj)⟩

theorem forces_successor_map :
    S.Forces ![D.successor.graph, D.carrier, D.carrier] ⊤ (SetLanguage.mapsTo 0 1 2) := by
  simp only [SymmetricSystem.Forces, SetLanguage.mapsTo, SetLanguage.functionOn,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_mem,
    ForcingQuotient.AtomicData.forceFormula_equal, S.forces_edge, S.forces_orderedPair]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a p _ hm q hq
    change S.atomic.MemF p a D.successor.graph at hm
    rw [EdgeFamily.graph, S.mem_collect] at hm
    obtain ⟨r, hr, i, _, _, _, e⟩ := hm q hq
    refine ⟨r, hr, D.point i, ?_⟩
    intro b hb
    exact ⟨b, le_rfl, D.point (next i), D.point_mem b i, S.atomic.eq_mono hb e⟩
  · intro x p _ hx q hq
    obtain ⟨r, hr, i, he⟩ := D.exhaustive q x (S.atomic.mem_mono hq hx)
    refine ⟨r, hr, D.point (next i), D.successor.active_app
      ⟨i, le_top, he, S.atomic.eq_refl r _⟩, ?_⟩
    intro z a ha happ
    exact D.successor_app.mp ((S.app_congr (S.atomic.eq_refl a _) (S.atomic.eq_mono ha he)
      (S.atomic.eq_refl a _)).mp happ)
  · intro x y p _ _ q _ hxy
    exact D.successor_range hxy

/-- The one invariant graph is forced to be a permutation of the carrier. -/
theorem forces_successor :
    S.Forces ![D.carrier, D.successor.graph] ⊤
      ((SetLanguage.injection 1 0 0).conj (SetLanguage.surjection 1 0 0)) := by
  have hmap := D.forces_successor_map
  simp only [SymmetricSystem.Forces, SetLanguage.injection, SetLanguage.surjection,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_mem,
    ForcingQuotient.AtomicData.forceFormula_equal, S.forces_edge] at hmap ⊢
  have hv : ![D.carrier, D.successor.graph] ∘ ![1, 0, 0] =
      ![D.successor.graph, D.carrier, D.carrier] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine ⟨⟨hmap, ?_⟩, hmap, ?_⟩
  · intro x y z p _ _ q _ _ r _ he
    exact D.successor_inj he.1 he.2
  · intro y p _ hy q hq
    obtain ⟨r, hr, i, he⟩ := D.exhaustive q y (S.atomic.mem_mono hq hy)
    refine ⟨r, hr, D.point (prev i), D.point_mem r _, D.successor_app.mpr ?_⟩
    rwa [next_prev]

end
end Halving.Cycles.Coordinates
