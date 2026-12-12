/- Paper reference: Halving-and-doubling.latex, §5, (1).
Both coordinates can be placed at consecutive levels with a common starting level. -/

import Halving.DiagramsAmalgamation

/-!
# Density of pairs at the distinguished drops

The starting diagram can vary. We first choose both of its coordinates
at a common level while covering the required labels. Then both are placed
at the distinguished drop from the next level. Thus the argument constrains
the two consecutive positions simultaneously.
-/

namespace Halving.Diagrams.Levels

open Halving.Support
open scoped Cardinal

universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- Two diagrams with a common, specified source level. The distinguished
arrow determines the preceding condition without any casts. -/
structure Step (h : I → ℕ) (t : J → ℕ) (e : ∀ k, C.Hom (k+1) k) where
  n : ℕ
  labI : C.Arrow (n+1) → I
  labS : C.Arrow (n+1) → J
  injI : Function.Injective labI
  injS : Function.Injective labS
  gradeI : ∀ x, h (labI x) = x.dst
  gradeS : ∀ x, t (labS x) = x.dst

namespace Step

variable {e : ∀ k, C.Hom (k+1) k} (z : Step h t e)

abbrev qI : C.Diagram h := ⟨z.n+1, z.labI, z.injI, z.gradeI⟩
abbrev qS : C.Diagram t := ⟨z.n+1, z.labS, z.injS, z.gradeS⟩
abbrev pI := z.qI.sub ⟨z.n, e z.n⟩
abbrev pS := z.qS.sub ⟨z.n, e z.n⟩
abbrev p : C.Pair h t := (z.pI, z.pS)
abbrev q : C.Pair h t := (z.qI, z.qS)

theorem le : z.q ≤ z.p :=
  ⟨WithTop.coe_le_coe.mpr (z.qI.le_sub _), WithTop.coe_le_coe.mpr (z.qS.le_sub _)⟩

theorem labels_subset : C.labels z.p ⊆ C.labels z.q := C.labels_anti z.le

theorem pI_ne : z.p.1 ≠ ⊤ := WithTop.coe_ne_top
theorem pS_ne : z.p.2 ≠ ⊤ := WithTop.coe_ne_top
theorem qI_ne : z.q.1 ≠ ⊤ := WithTop.coe_ne_top
theorem qS_ne : z.q.2 ≠ ⊤ := WithTop.coe_ne_top

theorem bounded : ∀ x ∈ C.labels z.p, level h t x ≤ z.n := by
  rintro (i | j) e
  · exact z.pI.bound _ ((C.inl_mem_labels _ _).mp e)
  · exact z.pS.bound _ ((C.inr_mem_labels _ _).mp e)

end Step

private theorem extend_drop (sm : C.SmallArrows 𝔠) (pool : Supplies h)
    (e : ∀ k, C.Hom (k+1) k) (r : C.Diagram h) (n : ℕ) (hr : r.level = n) :
    ∃ f : C.Arrow (n+1) → I, ∃ (inj : Function.Injective f) (grade : ∀ x, h (f x) = x.dst),
      (Diagram.mk (n+1) f inj grade).sub ⟨n, e n⟩ = r := by
  subst n
  exact Diagram.extend_at sm pool r (e r.level)

/-- Two consecutive conditions, simultaneously available below any
given starting condition and covering the specified small support. -/
theorem step_dense (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (m : C.HasMergers)
    (hi : Supplies h) (hs : Supplies t) (e : ∀ k, C.Hom (k+1) k)
    (A : Set (I ⊕ J)) (ha : #A ≤ 𝔠) (bound : ∃ n, ∀ x ∈ A, level h t x ≤ n)
    (r : C.Pair h t) : ∃ z : Step h t e, z.p ≤ r ∧ A ⊆ C.labels z.p := by
  obtain ⟨a, b, hab, ar, cover⟩ := pair_cover sm many m hi hs A ha bound r
  obtain ⟨f, fi, fg, fa⟩ := extend_drop sm hi e a a.level rfl
  obtain ⟨g, gi, gg, gb⟩ := extend_drop sm hs e b a.level hab.symm
  let z : Step h t e := ⟨a.level, f, g, fi, gi, fg, gg⟩
  have ep : z.p = ((a,b) : C.Pair h t) :=
    Prod.ext (congrArg WithTop.some fa) (congrArg WithTop.some gb)
  exact ⟨z, ep.le.trans ar, ep.symm ▸ cover⟩

/-- Both positions are in any upward closed set that contains the stronger
one. No density assertion with a preassigned first position is used. -/
theorem step_dense_below (sm : C.SmallArrows 𝔠) (many : C.ManyArrows 𝔠) (m : C.HasMergers)
    (hi : Supplies h) (hs : Supplies t) (e : ∀ k, C.Hom (k+1) k)
    (A : Set (I ⊕ J)) (ha : #A ≤ 𝔠) (bound : ∃ n, ∀ x ∈ A, level h t x ≤ n)
    (r : C.Pair h t) :
    ∃ z : Step h t e, z.q ≤ r ∧ z.p ≤ r ∧ A ⊆ C.labels z.p ∧ A ⊆ C.labels z.q := by
  obtain ⟨z, hp, cover⟩ := step_dense sm many m hi hs e A ha bound r
  exact ⟨z, z.le.trans hp, hp, cover, cover.trans z.labels_subset⟩

end Halving.Diagrams.Levels
