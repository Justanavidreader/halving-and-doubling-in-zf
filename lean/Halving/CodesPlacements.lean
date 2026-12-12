/- Paper reference: Halving-and-doubling.latex, §7.
Whole group elements place a minimal-level reference chain in a target ideal. -/

import Halving.CodesChains
import Halving.Ideals
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# From a minimal-level cofinal chain to all its placements

Here the group acts by order automorphisms of the diagram cone. A placement
is an entire group element carrying the representative ideal to the target
ideal. Distinct group elements may place the same sequence.
-/

namespace Halving.Codes

universe g d

/-- If the actions of two permutations agree on a diagram, they agree
on its subdiagrams as well. -/
structure Relabelling (G : Type g) (D : Type d) [Group G] [PartialOrder D] where
  act : G → D ≃o D
  mul : ∀ g k d, act (g * k) d = act g (act k d)
  subdiagram : ∀ {g k d}, act g d = act k d → ∀ e, d ≤ e → act g e = act k e

namespace Relabelling

variable {G : Type g} {D : Type d} [Group G] [PartialOrder D]
variable (r : Relabelling G D) {I J J' : Set D}

/-- All placements of a ground ideal at the current ideal. -/
abbrev Place (I J : Set D) := {g : G // ∀ d, r.act g d ∈ J ↔ d ∈ I}

/-- Relabelling the target ideal permutes all placements by left multiplication. -/
def relabel (I : Set D) (g : r.Place J J') : r.Place I J ≃ r.Place I J' :=
  (Equiv.mulLeft g.val).subtypeEquiv (by
    intro k
    change (∀ d, r.act k d ∈ J ↔ d ∈ I) ↔ (∀ d, r.act (g.val * k) d ∈ J' ↔ d ∈ I)
    simp only [r.mul, g.property])

/-- The arbitrarily chosen reference placement is only used to exhibit
a countable cone. It does not occur in the term or bit functions. -/
def allChains (c : CofinalChain I) (p : r.Place I J)
    (labels : D → Cut → Bool × Bool)
    (recover : ∀ d, Set.InjOn labels (Set.Ici d)) :
    Chains (r.Place I J) D where
  term k j := r.act k.val (c.seq j)
  cone := {d | d ∈ J ∧ r.act p.val (c.seq 0) ≤ d}
  count := by
    refine (c.count.image (r.act p.val)).mono ?_
    rintro d ⟨hd, hle⟩
    obtain ⟨x, rfl⟩ := (r.act p.val).surjective d
    exact ⟨x, ⟨(p.property _).mp hd, (r.act _).le_iff_le.mp hle⟩, rfl⟩
  enters k := by
    obtain ⟨d, hd⟩ := (r.act k.val).surjective (r.act p.val (c.seq 0))
    have md : d ∈ I := (k.property d).mp (hd.symm ▸ (p.property _).mpr (c.seq_mem 0))
    obtain ⟨n, hn⟩ := c.cofinal d md
    exact ⟨n, fun j hj => ⟨(k.property _).mpr (c.seq_mem j),
      hd ▸ (r.act _).monotone (hn.trans (c.mono hj))⟩⟩
  suffix h j hj := r.subdiagram h _ (c.mono hj)
  bits := labels
  roots := (recover _).mono (fun _ hd => hd.2)

/-- Simultaneous transport of ideal and generic label data induces precisely
the change of placement required by the least-separator lemma. -/
def transport (c : CofinalChain I) (p : r.Place I J) (p' : r.Place I J')
    (labels labels' : D → Cut → Bool × Bool)
    (recover : ∀ d, Set.InjOn labels (Set.Ici d))
    (recover' : ∀ d, Set.InjOn labels' (Set.Ici d))
    (g : r.Place J J') (move : ∀ d, labels' (r.act g.val d) = labels d) :
    (r.allChains c p labels recover).Transport (r.allChains c p' labels' recover') where
  place := r.relabel I g
  diagram k l j := by
    change r.act (g.val * k.val) (c.seq j) = r.act (g.val * l.val) (c.seq j) ↔ _
    rw [r.mul, r.mul, (r.act _).apply_eq_iff_eq]
    rfl
  labels k j := by
    change labels' (r.act (g.val * k.val) (c.seq j)) = _
    rw [r.mul, move]
    rfl

end Relabelling
end Halving.Codes
