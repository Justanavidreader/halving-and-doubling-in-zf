/- Paper reference: Halving-and-doubling.latex, §7.2, (8).
A condition test on local names produces a graph by collecting literal children. -/

import Halving.AssemblyBasic
import Halving.AssemblyStability
import Halving.LocalityTransport

/-!
# From tests at product conditions to a symmetric matching

A test declares an oriented edge between two local representatives. Tests
may be sparse at any one condition. Coverage asks for a test after
strengthening, and comparisons at a common condition use forced equality
of names. Closing the tests under forced equality gives a rule whose
graph can be assembled from the literal children of the input name.
-/

open OAI.PartitionConsistency.SetForcingNames
open Halving.Locality

namespace Halving.Forcing

noncomputable section

universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

/-- Partial oriented matching tests on the local representatives in the
diagram cone. Comparisons use forced equality at the testing condition. -/
structure ConditionTables (G : Geometry S L) (base : D) (X : S.Name) where
  test : Data Val → Set.Iic base → S.Name → S.Name → Prop
  support : Subgroup Γ
  small : support ∈ S.filter
  fixed : ∀ g ∈ support, g • X = X
  base_fixed : ∀ g ∈ support, G.onD g base = base
  mono : ∀ {d e r s x y}, e ≤ d → s ≤ r → test d r x y → test e s x y
  move : ∀ g, ∀ hg : g ∈ support, ∀ {d r x y}, test d r x y →
    test (G.onR g d) (G.coneIso (base_fixed g hg) r) (g • x) (g • y)
  endpoints : ∀ {d r x y}, test d r x y →
    G.AtData X (nameRank X.raw) d r.val x ∧ G.AtData X (nameRank X.raw) d r.val y
  asymm : ∀ {d r x y a b}, test d r x y → test d r a b →
    S.atomic.EqF (d, r.val) x b → S.atomic.EqF (d, r.val) y a → False
  single : ∀ {d r x y a b}, (test d r x y ∨ test d r y x) →
    (test d r a b ∨ test d r b a) → S.atomic.EqF (d, r.val) x a →
    S.atomic.EqF (d, r.val) y b

namespace ConditionTables

variable {G : Geometry S L} {base : D} {X : S.Name} (A : ConditionTables G base X)

/-- Find an actual matching test densely below the designated data
condition. The data condition can vary independently of the support. -/
def Covers (d₀ : Data Val) : Prop :=
  ∀ {d : Data Val} {r : Set.Iic base} {x : S.Name}, d ≤ d₀ →
    G.AtData X (nameRank X.raw) d r.val x →
    ∃ e ≤ d, ∃ s ≤ r, ∃ y, A.test e s x y ∨ A.test e s y x

/-- Close the test under equality forced at the testing condition. -/
def edge (p : Data Val × D) (x y : S.Name) : Prop :=
  ∃ h : p.2 ≤ base, ∃ a b : S.Name,
    S.atomic.EqF p x a ∧ S.atomic.EqF p y b ∧ A.test p.1 ⟨p.2, h⟩ a b

variable {p q : Data Val × D} {x y z a b : S.Name}

private theorem edge_mono (h : q ≤ p) (he : A.edge p x y) : A.edge q x y := by
  obtain ⟨hp, a, b, hx, hy, ht⟩ := he
  refine ⟨h.2.trans hp, a, b, S.atomic.eq_mono h hx, S.atomic.eq_mono h hy, ?_⟩
  exact A.mono h.1 h.2 ht

private theorem edge_congr (hx : S.atomic.EqF p x a) (hy : S.atomic.EqF p y b)
    (he : A.edge p x y) : A.edge p a b := by
  obtain ⟨hp, c, d, ex, ey, ht⟩ := he
  exact ⟨hp, c, d, S.atomic.eq_trans (S.atomic.eq_symm hx) ex,
    S.atomic.eq_trans (S.atomic.eq_symm hy) ey, ht⟩

private theorem edge_move (g : Γ) (hg : g ∈ A.support) (he : A.edge p x y) :
    A.edge (S.move g p) (g • x) (g • y) := by
  obtain ⟨hp, a, b, hx, hy, ht⟩ := he
  have h : S.move g p = (G.onR g p.1, G.onD g p.2) := G.move g _ _
  have hx' := (S.eq_symmetry g _ _ _).mp hx
  have hy' := (S.eq_symmetry g _ _ _).mp hy
  rw [h] at hx' hy' ⊢
  exact ⟨((G.onD g).monotone hp).trans_eq (A.base_fixed g hg), _, _, hx', hy',
    A.move g hg (r := ⟨p.2, hp⟩) ht⟩

def rule : NameEdges X where
  edge := A.edge
  support := A.support
  small := A.small
  fixed := A.fixed
  mono := A.edge_mono
  congr := A.edge_congr
  move g hg _ _ _ := A.edge_move g hg

private theorem compare (h : p.2 ≤ base) (he : A.edge p x y ∨ A.edge p y x) :
    ∃ a b : S.Name, S.atomic.EqF p x a ∧ S.atomic.EqF p y b ∧
      (A.test p.1 ⟨p.2, h⟩ a b ∨ A.test p.1 ⟨p.2, h⟩ b a) := by
  rcases he with ⟨_, a, b, hx, hy, ht⟩ | ⟨_, b, a, hy, hx, ht⟩
  · exact ⟨a, b, hx, hy, Or.inl ht⟩
  · exact ⟨a, b, hx, hy, Or.inr ht⟩

variable {d₀ : Data Val}

/-- An arbitrary member name can first be refined to a local child of
the input, then to a test, and finally to a literal entry of the graph. -/
theorem cover (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hc : A.Covers d₀) (hq : q ≤ (d₀, base)) (hx : S.atomic.MemF q x X) :
    ∃ t, t ≤ q ∧ ∃ y, S.atomic.MemF t y X ∧ A.rule.family.Neighbours t x y := by
  obtain ⟨d, hd, r, hr, a, ha, hrank, hm, heq⟩ :=
    G.local_member local_dense (d := q.1) (r := q.2) hx
  let r₀ : Set.Iic base := ⟨r, hr.trans hq.2⟩
  obtain ⟨e, he, s, hs, y, ht⟩ :=
    hc (r := r₀) (hd.trans hq.1) ⟨ha, hrank.le, hm⟩
  have hse : (e, s.val) ≤ (d, r) := ⟨he, hs⟩
  have hsq : (e, s.val) ≤ q := hse.trans ⟨hd, hr⟩
  have hxy := S.atomic.eq_mono hse heq
  have hy : S.atomic.MemF (e, s.val) y X :=
    ht.elim (fun h => (A.endpoints h).2.2.2) (fun h => (A.endpoints h).1.2.2)
  have hpair : A.edge (e, s.val) x y ∨ A.edge (e, s.val) y x :=
    ht.imp (fun h => ⟨s.property, a, y, hxy, S.atomic.eq_refl _ _, h⟩)
      (fun h => ⟨s.property, y, a, S.atomic.eq_refl _ _, hxy, h⟩)
  obtain ⟨t, hts, ht⟩ := A.rule.neighbours_below (S.atomic.mem_mono hsq hx) hy hpair
  exact ⟨t, hts.trans hsq, y, S.atomic.mem_mono hts hy, ht⟩

/-- The comparisons on representatives transfer to the active entries
of the literal graph. The edge family supplies the density refinement
for graph membership. -/
theorem coherent (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hc : A.Covers d₀) : A.rule.family.Coherent (d₀, base) X := by
  refine ⟨fun _ _ => A.cover local_dense hc, ?_, ?_⟩
  · intro p _ x y hxy hyx
    obtain ⟨_, a, b, hxa, hyb, h₁⟩ := A.rule.of_active hxy
    obtain ⟨_, c, d, hyc, hxd, h₂⟩ := A.rule.of_active hyx
    exact A.asymm h₁ h₂ (S.atomic.eq_trans (S.atomic.eq_symm hxa) hxd)
      (S.atomic.eq_trans (S.atomic.eq_symm hyb) hyc)
  · intro p hp x y z hxy hxz
    obtain ⟨a, b, hxa, hyb, h₁⟩ := A.compare hp.2 (A.rule.of_neighbours hxy)
    obtain ⟨c, d, hxc, hzd, h₂⟩ := A.compare hp.2 (A.rule.of_neighbours hxz)
    have hbd := A.single h₁ h₂ (S.atomic.eq_trans (S.atomic.eq_symm hxa) hxc)
    exact S.atomic.eq_trans hyb (S.atomic.eq_trans hbd (S.atomic.eq_symm hzd))

theorem forces_matching [OrderTop (Data Val × D)]
    (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hc : A.Covers d₀) : S.Forces ![X, A.rule.family.graph] (d₀, base) matching :=
  A.rule.family.forces_graph (A.coherent local_dense hc)

end ConditionTables

/-- A source of covered condition tests after strengthening an infinite
name's condition. Locality is required densely for the input system. -/
def HasConditionTables (G : Geometry S L) (p : Data Val × D) : Prop :=
  (∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ) ∧
    ∀ (X : S.Name) (q : Data Val × D), q ≤ p → S.Forces ![X] q infiniteSet →
      ∃ r, r ≤ q ∧ ∃ A : ConditionTables G r.2 X, A.Covers r.1

theorem hasLocalEdges_of_conditionTables {G : Geometry S L} {p : Data Val × D}
    (h : HasConditionTables G p) : HasLocalEdges S p := by
  intro X q hq hx
  obtain ⟨r, hr, A, hA⟩ := h.2 X q hq hx
  exact ⟨r, hr, A.rule.family, A.coherent h.1 hA⟩

end

end Halving.Forcing
