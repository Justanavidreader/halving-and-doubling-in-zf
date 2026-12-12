/- Paper reference: Halving-and-doubling.latex, §1, Theorem 1.
The two assertions are expressed with internal graphs in the language of pure set theory. -/

import Halving.InfinityBasic
import OAI.SetTheory.PartitionConsistency.Forcing.HalvingTools

/-!
# The two sentences in the pure language of set theory

The external Boolean used to index two maps is never an internal choice
function. All quantifiers in the two sentences range over internal sets.
A pairing is read off the Kuratowski pairs in a single set graph. The
relevant graph can always be separated from an arbitrary code in ZF.
Two disjoint self-embeddings are equivalent to doubling by Cantor–Bernstein.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.SetForcingNames

namespace Halving

/-- Ignore the direction of one edge of a directed matching. -/
def adjacent {n} (f x y : Fin n) : Formula n :=
  (edge f x y).disj (edge f y x)

/-- Variables 0 and 1 are X and the oriented graph. Each x ∈ X has a
neighbour in X, edges are asymmetric and each vertex has at most one neighbour. -/
def matching : Formula 2 :=
  .conj (.all (.imp (.mem 2 0) (.ex (.conj (.mem 3 0) (adjacent 1 2 3)))))
    (.conj (.all (.all (.imp (edge 1 2 3) (.neg (edge 1 3 2)))))
      (.all (.all (.all (.imp (.conj (adjacent 1 2 3) (adjacent 1 2 4)) (.equal 3 4))))))

/-- The variables are X, f, g. We test disjointness on X. -/
def twoCopies : Formula 3 :=
  .conj (injection 1 0 0) (.conj (injection 2 0 0)
    (.all (.all (.all (.imp (.conj (.mem 3 0) (.mem 4 0))
      (.neg (.conj (edge 1 3 5) (edge 2 4 5))))))))

def universalHalving : Sentence := .all (.imp infiniteSet (.ex matching))
def universalDoubling : Sentence := .all (.imp infiniteSet (.ex (.ex twoCopies)))
def separationTheory : Theory := ZF ∪ {universalHalving, universalDoubling.neg}

namespace Forcing

universe u v w
variable {P : Type w} [PartialOrder P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

/-- Application of a set graph, ignoring direction at a single condition.
For the forcing of disjunction one must pass to a dense set of extensions. -/
def Joined (p : P) (f x y : S.Name) : Prop := S.App p f x y ∨ S.App p f y x

theorem forces_adjacent {n} (v : Fin n → S.Name) (p : P) (f x y : Fin n) :
    S.Forces v p (adjacent f x y) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ Joined S r (v f) (v x) (v y) := by
  simp only [adjacent, SymmetricSystem.Forces, S.atomic.forceFormula_disj, S.forces_edge, Joined]

theorem forces_matching {p : P} {X f : S.Name}
    (total : ∀ (x : S.Name) (q : P), q ≤ p → S.atomic.MemF q x X →
      ∃ r, r ≤ q ∧ ∃ y : S.Name, S.atomic.MemF r y X ∧ Joined S r f x y)
    (asymmetry : ∀ q, q ≤ p → ∀ x y : S.Name, S.App q f x y → ¬ S.App q f y x)
    (unique : ∀ q, q ≤ p → ∀ x y z : S.Name,
      Joined S q f x y → Joined S q f x z → S.atomic.EqF q y z) :
    S.Forces ![X,f] p matching := by
  simp only [SymmetricSystem.Forces, matching, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_mem,
    ForcingQuotient.AtomicData.forceFormula_equal,
    S.forces_edge, forces_adjacent]
  refine ⟨?_,?_,?_⟩
  · intro x q hq hx t ht
    obtain ⟨r,hr,y,hy,hedge⟩ := total x t (ht.trans hq) (S.atomic.mem_mono ht hx)
    refine ⟨r,hr,y,hy,?_⟩
    intro s hs
    exact ⟨s,le_rfl,hedge.imp (S.app_mono hs) (S.app_mono hs)⟩
  · intro x y q hq hxy r hr hyx
    exact asymmetry r (hr.trans hq) x y (S.app_mono hr hxy) hyx
  · intro x y z q hq h
    apply S.atomic_regular.1
    intro r hr
    obtain ⟨s,hs,hxy⟩ := h.1 r hr
    obtain ⟨t,ht,hxz⟩ := h.2 s (hs.trans hr)
    refine ⟨t,ht.trans hs,unique t (ht.trans (hs.trans (hr.trans hq))) x y z ?_ hxz⟩
    exact hxy.imp (S.app_mono ht) (S.app_mono ht)

end Forcing
end Halving
