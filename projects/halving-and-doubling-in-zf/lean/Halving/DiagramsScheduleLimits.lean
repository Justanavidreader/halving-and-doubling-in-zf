/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Compatible loop families remain countable at limits, without a stage-size bound. -/

import Halving.Diagrams

/-!
# Countability at a limit without a bound on stage size

A family of loops is compatible if each pair has a common loop extension.
At a limit of thin stages, such a family under a fixed arrow remains
countable. Unlike the reflection argument for countable stages, this proof
uses the strict increase in target level in an insertion. It applies even
to the schedule of length continuum without CH.
-/

namespace Halving.Diagrams

universe u v

variable {A : Type u} [PartialOrder A] {I : Type v} [LinearOrder I]

/-- Local properties of arrows in the union of an increasing family.
Only the traces of bounded compatible sets on initial segments are required
to be countable. A new divisor x of an earlier y has a previous arrow k
strictly higher in target than y bounding all previous divisors of x. -/
structure ThinStages (birth : A → I) (dst : A → ℕ) (h : ℕ) : Prop where
  thin : ∀ (a : A) (U : Set A) (i : I), birth a ≤ i →
    (∀ x ∈ U, x ≤ a) → (∀ x ∈ U, birth x ≤ i) →
    (∀ x ∈ U, ∀ y ∈ U, ∃ w, x ≤ w ∧ y ≤ w ∧ dst w = h) → U.Countable
  fall : Antitone dst
  down : ∀ x, dst x ≤ h
  joins : ∀ ⦃x y w⦄, x ≤ w → y ≤ w →
    ∃ z, Joins x y z ∧ birth z ≤ max (birth x) (birth y)
  same_head : ∀ ⦃x z t⦄, x ≤ z → birth z = birth x →
    birth t < birth x → t ≤ z → t ≤ x
  lower : ∀ ⦃x y⦄, x ≤ y → birth y < birth x →
    ∃ k, birth k < birth x ∧ dst y < dst k ∧ k ≤ y ∧
      ∀ ⦃t⦄, birth t < birth x → t ≤ x → t ≤ k

namespace ThinStages

variable {birth : A → I} {dst : A → ℕ} {h : ℕ}
variable (D : ThinStages birth dst h)

include D

theorem loop_birth {x y : A} (hxy : x ≤ y) (hy : dst y = h) :
    birth x ≤ birth y := by
  by_contra! e
  obtain ⟨k, _, hk, _⟩ := D.lower hxy e
  exact hk.not_ge ((D.down k).trans_eq hy.symm)

/-- Pairwise loop compatibility makes different birth stages comparable. -/
theorem earlier {t x w : A} (ht : birth t < birth x)
    (htw : t ≤ w) (hxw : x ≤ w) (hw : dst w = h) : t ≤ x := by
  obtain ⟨z, j, hz⟩ := D.joins hxw htw
  rw [max_eq_left ht.le] at hz
  have hl : dst z = h := le_antisymm (D.down z) (hw.symm.trans_le (D.fall (j.least hxw htw)))
  exact D.same_head j.left (le_antisymm hz (D.loop_birth j.left hl)) ht j.right

variable [WellFoundedLT I]

/-- Descend through earlier stages until the upper bound belongs to the
specified cut. Its target remains strictly above the target of a. -/
theorem lower_in_cut {M : Set A}
    (cut : ∀ ⦃t x⦄, t ∈ M → x ∉ M → birth t < birth x)
    {a x : A} (ha : a ∈ M) (hx : x ∉ M) (hxa : x ≤ a) :
    ∃ k ∈ M, dst a < dst k ∧ ∀ t ∈ M, t ≤ x → t ≤ k := by
  induction hi : birth x using WellFoundedLT.induction generalizing x with
  | ind i ih =>
    obtain ⟨k, hk, hd, hka, bound⟩ := D.lower hxa (cut ha hx)
    have hb : ∀ t ∈ M, t ≤ x → t ≤ k := fun _ ht h => bound (cut ht hx) h
    by_cases hm : k ∈ M
    · exact ⟨k, hm, hd, hb⟩
    obtain ⟨z, hz, hdz, hz'⟩ := ih (birth k) (hk.trans_eq hi) hm hka rfl
    exact ⟨z, hz, hdz, fun t ht h => hz' t ht (hb t ht h)⟩

/-- Given unboundedly many births beyond every countable list of stages,
there is a single later trace which defeats *all* the bounds at i whose
drop is at most d. At the successor step use the induction hypothesis
countably often, then pass to a higher target in the union of the cuts. -/
theorem defeat {U : Set A}
    (compat : ∀ x ∈ U, ∀ y ∈ U, ∃ w, x ≤ w ∧ y ≤ w ∧ dst w = h)
    (later : ∀ f : ℕ → I, ∃ x ∈ U, ∀ n, f n < birth x) (d : ℕ) (i : I) :
    ∃ j : I, ∀ a : A, birth a ≤ i → h - dst a ≤ d →
      (∀ x ∈ U, birth x ≤ j → x ≤ a) → False := by
  induction d generalizing i with
  | zero =>
    obtain ⟨x, hx, late⟩ := later (fun _ => i)
    refine ⟨birth x, fun a ha hd hb => ?_⟩
    have hl : dst a = h := le_antisymm (D.down a) (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hd))
    exact (late 0).not_ge ((D.loop_birth (hb x hx le_rfl) hl).trans ha)
  | succ d ih =>
    obtain ⟨next, step⟩ := Classical.skolem.mp ih
    let s : ℕ → I := Nat.rec i (fun _ j => next j)
    obtain ⟨x, hx, late⟩ := later s
    refine ⟨birth x, fun a ha hd hb => ?_⟩
    let M := {t : A | ∃ n, birth t ≤ s n}
    have cut : ∀ ⦃t y⦄, t ∈ M → y ∉ M → birth t < birth y := by
      rintro t y ⟨n, hn⟩ hy
      exact lt_of_not_ge fun he => hy ⟨n, he.trans hn⟩
    have out : x ∉ M := fun ⟨n, hn⟩ => (late n).not_ge hn
    obtain ⟨k, ⟨n, hn⟩, high, bound⟩ :=
      D.lower_in_cut cut (show a ∈ M from ⟨0, ha⟩) out (hb x hx le_rfl)
    have smaller : h - dst k ≤ d :=
      Nat.le_of_lt_succ ((Nat.sub_lt_sub_left (high.trans_le (D.down k)) high).trans_le hd)
    apply step (s n) k hn smaller
    intro t ht htn
    have old : t ∈ M := ⟨n + 1, htn⟩
    obtain ⟨w, htw, hxw, hw⟩ := compat t ht x hx
    exact bound t old (D.earlier (cut old out) htw hxw hw)

/-- Thinness passes to the union, regardless of the cardinalities of its
proper stages. -/
theorem countable_loops {a : A} {U : Set A}
    (bounded : ∀ x ∈ U, x ≤ a)
    (compat : ∀ x ∈ U, ∀ y ∈ U, ∃ w, x ≤ w ∧ y ≤ w ∧ dst w = h) :
    U.Countable := by
  by_contra hu
  have trace (i : I) : {x ∈ U | birth x ≤ i}.Countable :=
    D.thin a _ (max (birth a) i) (le_max_left _ _)
      (fun x hx => bounded x hx.1) (fun _ hx => hx.2.trans (le_max_right _ _))
      (fun x hx y hy => compat x hx.1 y hy.1)
  have later (f : ℕ → I) : ∃ x ∈ U, ∀ n, f n < birth x := by
    by_contra! small
    apply hu
    refine (Set.countable_iUnion (fun n => trace (f n))).mono ?_
    intro x hx
    obtain ⟨n, hn⟩ := small x hx
    exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
  obtain ⟨_, defeat⟩ := D.defeat compat later (h - dst a) (birth a)
  exact defeat a le_rfl le_rfl (fun x hx _ => bounded x hx)

end ThinStages
end Halving.Diagrams
