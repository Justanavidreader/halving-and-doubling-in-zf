/- Paper reference: Halving-and-doubling.latex, §8, preservation of CH.
The sentence below avoids constants for either ordinal and quantifies
over sets of the internal membership language throughout. -/

import Halving.Language

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage

namespace Halving

noncomputable abbrev omegaOne : ZFSet.{0} := (Ordinal.omega 1).toZFSet

/-- Membership in N is closed under adjoining the predecessor to itself,
and N contains the empty set. -/
def inductiveSet {n} (a : Fin n) : Formula n :=
  Formula.rename ![a]
    ((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
      (Formula.all ((Formula.mem 1 0).imp
        (Formula.ex ((Formula.mem 2 0).conj (successor 2 1))))) : Formula 1)

/-- N is the least inductive set. -/
def omegaObject : Formula 1 :=
  .conj (inductiveSet 0) (.all (.imp (inductiveSet 1) (subset 0 1)))

/-- With free variables N and A, A is a transitive set of transitive
sets (hence an ordinal in ZF), and every member of A injects into N. -/
def smallOrdinal : Formula 2 :=
  .conj (transitiveSet 1) (.conj (.all (.imp (.mem 2 1) (transitiveSet 2)))
    (.all (.imp (.mem 2 1) (.ex (injection 3 2 0)))))

/-- Each subset of N is a section of the internal binary relation R on A × N.
Variables N, A, R, Y, a, n have indices 0 through 5. -/
def coversReals : Formula 3 :=
  .all (.imp (subset 3 0) (.ex (.conj (.mem 4 1)
    (.all (.imp (.mem 5 0) (.iff (.mem 5 3) (edge 2 4 5)))))))

/-- In ZF, a surjective enumeration of the reals by an ordinal all of
whose proper initial segments are countable has length ω₁ by Cantor's
theorem. Least preimages provide the reverse injection. -/
def continuumHypothesis : Sentence :=
  .ex (.conj omegaObject (.ex (.conj smallOrdinal (.ex coversReals))))

def fullTheory : Theory := separationTheory ∪ {continuumHypothesis}

end Halving
