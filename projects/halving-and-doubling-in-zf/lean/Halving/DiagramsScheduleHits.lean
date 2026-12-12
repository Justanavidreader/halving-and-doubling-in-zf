/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Valid scheduled requests are read and realized at later stages. -/

import Halving.DiagramsChart
import Halving.DiagramsScheduleCodes
import Halving.DiagramsScheduleIteration

/-!
# Reading and realizing diagram requests

A command may be invalid. The step condition only requires a witness for
each interpretation that satisfies its hypotheses. Slot injectivity gives
uniqueness of each such interpretation. A merger additionally seals all
arrows below its new links, which is used to verify exact overlaps after
arbitrary further extensions.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I]
variable {A B : Chart I} {c : Command I}

/-- The fields relevant to an insertion. -/
def ReadPath (c : Command I) (A : Chart I) (a : A.C.Hom c.h (c.k + 1))
    (e : A.C.Hom (c.k + 1) c.k) (P : Path a) : Prop :=
  A.slot a = c.a ∧ A.slot e = c.e ∧ ∀ n, A.slot (P.n n) = c.n n

/-- The row levels of a merging command. -/
abbrev row (c : Command I) (i : Fin c.k) : ℕ := c.q i.val

/-- Each marked pair specifies the two generators of the common cone.
A missing mark gives an empty overlap. -/
def ReadMerge (c : Command I) (A : Chart I) (P : A.C.Plan (row c)) : Prop :=
  ∀ i j l (x : A.C.Hom (row c i) l) (y : A.C.Hom (row c j) l),
    (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩ ↔
      ∃ r, ∃ u : A.C.Hom (row c i) r, ∃ v : A.C.Hom (row c j) r,
        c.marks i.val j.val = some (r, A.slot u, A.slot v) ∧
        ∃ z, A.C.mul u z = x ∧ A.C.mul v z = y

theorem ReadPath.unique {a a' : A.C.Hom c.h (c.k + 1)} {e e' : A.C.Hom (c.k + 1) c.k}
    {P : Path a} {P' : Path a'} (R : ReadPath c A a e P) (R' : ReadPath c A a' e' P') :
    a = a' ∧ e = e' ∧ HEq P P' := by
  have ha := A.inj (R.1.trans R'.1.symm)
  subst a'
  refine ⟨rfl, A.inj (R.2.1.trans R'.2.1.symm), heq_of_eq ?_⟩
  have eq : P.n = P'.n := funext fun n => A.inj ((R.2.2 n).trans (R'.2.2 n).symm)
  cases P
  cases P'
  congr

theorem ReadMerge.unique {P Q : A.C.Plan (row c)}
    (R : ReadMerge c A P) (T : ReadMerge c A Q) : P = Q := by
  have eq : P.eqv = Q.eqv := by
    funext l
    apply Setoid.ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact (R i j l x y).trans (T i j l x y).symm
  cases P
  cases Q
  congr

/-- A successfully processed command, with fresh arrows for every valid
interpretation of its active fields. -/
def Hit (c : Command I) (A B : Chart I) : Prop :=
  ∃ h : A ≤ B,
    (c.insert = true → ∀ a e P, ReadPath c A a e P →
      ∃ m : B.C.Hom c.h c.h, (¬ ∃ x, (emb h).map x = m) ∧
        B.C.mul m ((emb h).map (A.C.mul a e)) = (emb h).map (A.C.mul a e) ∧
        Inserted B.birth (Arrow.mk (c.k + 1) ((emb h).map a))
          (Arrow.mk c.k ((emb h).map (A.C.mul a e))) (Arrow.mk c.h m)
          (fun n => Arrow.mk c.h ((emb h).map (P.n n)))) ∧
    (c.insert = false → ∀ P, (∀ i, row c i < c.h) → ReadMerge c A P →
      ∃ link : ∀ i, B.C.Hom c.h (row c i),
        (∀ i, ¬ ∃ x, (emb h).map x = link i) ∧
        (∀ i l (y : B.C.Hom (row c i) l), ∃ x, (emb h).map x = y) ∧
        ∀ i j l (x : A.C.Hom (row c i) l) (y : A.C.Hom (row c j) l),
          B.C.mul (link i) ((emb h).map x) = B.C.mul (link j) ((emb h).map y) ↔
            (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩)

end Halving.Diagrams.Levels.Chart
