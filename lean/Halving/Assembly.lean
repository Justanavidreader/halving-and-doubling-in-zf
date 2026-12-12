/- Paper reference: Halving-and-doubling.latex, §7.
Compatible matching tables on ideal fibres assemble into one symmetric graph. -/

import Halving.AssemblyBasic
import Halving.IdealsEvaluation
import Halving.Locality

/-!
# From matching tables on ideals to one symmetric graph

We use the local name quotients at a base diagram. Each first-coordinate
filter in the presentation carries a matching on every canonical fibre.
A positive test on two representatives has a first-coordinate witness
preserving that test at all filters containing it. Filters need not
decide the entire table at a single condition.

Only the first-coordinate conditions below a specified data condition
need be covered by the filters. The support fixes the base diagram and
the input name and transports the tests. It need not fix that data
condition.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient
open Halving.Locality

namespace Halving.Forcing

noncomputable section
universe u v

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

/-- Presentations of the ideal matchings from one base diagram. The
witness requirement is only for positive entries on admissible names. -/
structure LocalTables (G : Geometry S L) (base : D) (X : S.Name) where
  Index : Type v
  filter : Index → GenericFilter (Data Val)
  input : G.Local base X
  cone : G.InCone base
  local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ
  table : ∀ i, (G.representation (filter i) input cone).Table
  valid : ∀ i I, IsOrientedMatching (table i I)
  witness : ∀ i r x y, (G.localNames (filter i) (nameRank X.raw) input cone).test
      (table i) r x y → ∃ d : Data Val, d ∈ filter i ∧
      ∀ j, d ∈ filter j → (G.localNames (filter j) (nameRank X.raw) input cone).test
        (table j) r x y

namespace LocalTables

variable {G : Geometry S L} {base : D} {X : S.Name} (A : LocalTables G base X)

abbrev names (i : A.Index) :=
  G.localNames (A.filter i) (nameRank X.raw) A.input A.cone

abbrev test (i : A.Index) := (A.names i).test (A.table i)

/-- The part of the first forcing represented by the filters. -/
def Through (d : Data Val) : Prop :=
  ∀ e : Data Val, e ≤ d → ∃ i, e ∈ A.filter i

/-- Covariance of the tests before forming the graph. For each target
filter the pullback gives a source filter. This orientation also allows
several indices representing the same filter. -/
structure Covariant where
  support : Subgroup Γ
  small : support ∈ S.filter
  fixed : ∀ g ∈ support, g • X = X
  base_fixed : ∀ g ∈ support, G.onD g base = base
  pull : ∀ g, ∀ hg : g ∈ support, ∀ i : A.Index, ∃ j : A.Index,
    (∀ d : Data Val, G.onR g d ∈ A.filter i → d ∈ A.filter j) ∧
    ∀ (r : Set.Iic base) (x y : S.Name), A.test j r x y →
      A.test i ⟨G.onD g r.val, ((G.onD g).monotone r.property).trans_eq (base_fixed g hg)⟩
        (g • x) (g • y)

/-- An edge specified at a product condition. Representatives can differ
from the endpoints by equality forced at this very condition. -/
def edge (p : Data Val × D) (x y : S.Name) : Prop :=
  ∃ h : p.2 ≤ base, ∃ a b : S.Name, S.atomic.EqF p x a ∧ S.atomic.EqF p y b ∧
    ∀ i, p.1 ∈ A.filter i → A.test i ⟨p.2, h⟩ a b

variable {p q : Data Val × D} {x y z : S.Name}

private theorem up {F : GenericFilter (Data Val)} {e d : Data Val}
    (h : e ≤ d) (he : e ∈ F) : d ∈ F := F.lower h he

theorem edge_mono (h : q ≤ p) (he : A.edge p x y) : A.edge q x y := by
  obtain ⟨hp, a, b, hx, hy, t⟩ := he
  refine ⟨h.2.trans hp, a, b, S.atomic.eq_mono h hx, S.atomic.eq_mono h hy, ?_⟩
  intro i hi
  exact (A.names i).test_mono (A.table i) h.2 (t i (up h.1 hi))

theorem edge_congr {a b : S.Name} (hx : S.atomic.EqF p x a) (hy : S.atomic.EqF p y b)
    (he : A.edge p x y) : A.edge p a b := by
  obtain ⟨hp, u, v, ex, ey, t⟩ := he
  exact ⟨hp, u, v, S.atomic.eq_trans (S.atomic.eq_symm hx) ex,
    S.atomic.eq_trans (S.atomic.eq_symm hy) ey, t⟩

variable (m : A.Covariant)

theorem edge_move (g : Γ) (hg : g ∈ m.support) (he : A.edge p x y) :
    A.edge (S.move g p) (g • x) (g • y) := by
  obtain ⟨hp, a, b, hx, hy, t⟩ := he
  have h : S.move g p = (G.onR g p.1, G.onD g p.2) := G.move g _ _
  have hx' := (S.eq_symmetry g _ _ _).mp hx
  have hy' := (S.eq_symmetry g _ _ _).mp hy
  rw [h] at hx' hy' ⊢
  refine ⟨((G.onD g).monotone hp).trans_eq (m.base_fixed g hg), _, _, hx', hy', ?_⟩
  intro i hi
  obtain ⟨j, hj, move⟩ := m.pull g hg i
  exact move ⟨p.2, hp⟩ a b (t j (hj _ hi))

def rule : NameEdges X where
  edge := A.edge
  support := m.support
  small := m.small
  fixed := m.fixed
  mono := A.edge_mono
  congr := A.edge_congr
  move g hg _ _ _ := A.edge_move m g hg

/-- All edges visible at a condition can be tested in any one of the
presentations through its first coordinate. -/
theorem read_edge (i : A.Index) (hi : p.1 ∈ A.filter i) (hp : p.2 ≤ base)
    (he : A.edge p x y) :
    (A.names i).Active (A.table i) ⟨p.2, hp⟩ x y := by
  obtain ⟨_, a, b, hx, hy, t⟩ := he
  exact ⟨a, b, ⟨p.1, hi, hx⟩, ⟨p.1, hi, hy⟩, t i hi⟩

theorem read_neighbours (i : A.Index) (hi : p.1 ∈ A.filter i) (hp : p.2 ≤ base)
    (he : (A.rule m).family.Neighbours p x y) :
    (A.names i).Neighbours (A.table i) ⟨p.2, hp⟩ x y :=
  ((A.rule m).of_neighbours he).imp (A.read_edge i hi hp) (A.read_edge i hi hp)

private theorem write_test {i : A.Index} {r : Set.Iic base}
    (ht : A.test i r x y) :
    ∃ d : Data Val, d ∈ A.filter i ∧ ∀ e ≤ d, A.edge (e, r.val) x y := by
  obtain ⟨d, hd, h⟩ := A.witness i r x y ht
  refine ⟨d, hd, ?_⟩
  intro e he
  exact ⟨r.property, x, y, S.atomic.eq_refl _ _, S.atomic.eq_refl _ _,
    fun j hj => h j (up he hj)⟩

private theorem write_pair {i : A.Index} {r : Set.Iic base}
    (ht : A.test i r x y ∨ A.test i r y x) :
    ∃ d : Data Val, d ∈ A.filter i ∧
      ∀ e ≤ d, A.edge (e, r.val) x y ∨ A.edge (e, r.val) y x := by
  rcases ht with ht | ht
  · obtain ⟨d, hd, h⟩ := A.write_test ht
    exact ⟨d, hd, fun e he => Or.inl (h e he)⟩
  · obtain ⟨d, hd, h⟩ := A.write_test ht
    exact ⟨d, hd, fun e he => Or.inr (h e he)⟩

private theorem combine {F : GenericFilter (Data Val)} {c d e : Data Val}
    (hc : c ∈ F) (hd : d ∈ F) (he : e ∈ F) :
    ∃ k : Data Val, k ≤ c ∧ k ≤ d ∧ k ≤ e := by
  obtain ⟨a, ha, hac, had⟩ := F.directed _ hc _ hd
  obtain ⟨k, hka, hke⟩ := compatible_of_mem F ha he
  exact ⟨k, hka.trans hac, hka.trans had, hke⟩

variable {d : Data Val}

/-- A member is locally equal to an admissible name. Find its mate
in one table and combine the two membership witnesses and the edge
witness at a common stronger data condition. -/
theorem cover (through : A.Through d) (hq : q ≤ (d, base)) (hx : S.atomic.MemF q x X) :
    ∃ t, t ≤ q ∧ ∃ y, S.atomic.MemF t y X ∧ (A.rule m).family.Neighbours t x y := by
  obtain ⟨e, he, s, hs, a, ha, hα, hm, heq⟩ :=
    G.local_member A.local_dense (d := q.1) (r := q.2) hx
  let r : Set.Iic base := ⟨s, hs.trans hq.2⟩
  obtain ⟨i, hi⟩ := through e (he.trans hq.1)
  have hadm : (A.names i).adm r a := ⟨ha, hα.le, e, hi, hm⟩
  obtain ⟨y, hy, ht⟩ := (A.names i).test_cover (A.table i) (A.valid i) hadm
  obtain ⟨b, hb, hh⟩ := A.write_pair (r := r) (i := i) ht
  obtain ⟨c, hc, hyX⟩ := hy.2.2
  obtain ⟨k, hke, hkb, hkc⟩ := combine hi hb hc
  have hkq : (k, s) ≤ q := ⟨hke.trans he, hs⟩
  have hxy := S.atomic.eq_symm (S.atomic.eq_mono
    (show (k, s) ≤ (e, s) from ⟨hke, le_rfl⟩) heq)
  have hyy := S.atomic.eq_refl (k, s) y
  have hmem := S.atomic.mem_mono (show (k, s) ≤ (c, s) from ⟨hkc, le_rfl⟩) hyX
  have hpair : A.edge (k, s) x y ∨ A.edge (k, s) y x :=
    (hh k hkb).imp (A.edge_congr hxy hyy) (A.edge_congr hyy hxy)
  obtain ⟨t, htk, hne⟩ := (A.rule m).neighbours_below (S.atomic.mem_mono hkq hx) hmem hpair
  exact ⟨t, htk.trans hkq, y, S.atomic.mem_mono htk hmem, hne⟩

/-- Two actual entries can be compared at one filter through the given
condition. For uniqueness, the resulting equality holds on a dense set
of strengthenings and hence is forced at the original condition. -/
theorem coherent (through : A.Through d) : (A.rule m).family.Coherent (d, base) X := by
  refine ⟨fun _ _ => A.cover m through, ?_, ?_⟩
  · intro q hq x y hxy hyx
    obtain ⟨i, hi⟩ := through q.1 hq.1
    exact (A.names i).active_asymm (A.table i) (A.valid i)
      (A.read_edge i hi hq.2 ((A.rule m).of_active hxy))
      (A.read_edge i hi hq.2 ((A.rule m).of_active hyx))
  · intro q hq x y z hxy hxz
    apply S.atomic_regular.1
    intro t ht
    have ht' := ht.trans hq
    obtain ⟨i, hi⟩ := through t.1 ht'.1
    have h := (A.names i).neighbours_unique (A.table i) (A.valid i)
      (A.read_neighbours m i hi ht'.2 ((A.rule m).family.neighbours_mono ht hxy))
      (A.read_neighbours m i hi ht'.2 ((A.rule m).family.neighbours_mono ht hxz))
    obtain ⟨e, he, heq⟩ := h
    obtain ⟨k, hkt, hke⟩ := compatible_of_mem (A.filter i) hi he
    exact ⟨(k, t.2), ⟨hkt, le_rfl⟩, S.atomic.eq_mono
      (show (k, t.2) ≤ (e, t.2) from ⟨hke, le_rfl⟩) heq⟩

/-- The assembled graph satisfies the internal matching formula. -/
theorem forces_matching [OrderTop (Data Val × D)] (through : A.Through d) :
    S.Forces ![X, (A.rule m).family.graph] (d, base) matching :=
  (A.rule m).family.forces_graph (A.coherent m through)

end LocalTables
end
end Halving.Forcing
