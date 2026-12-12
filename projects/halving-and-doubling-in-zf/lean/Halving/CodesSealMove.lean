/- Paper reference: Halving-and-doubling.latex, §7.
Individual partial assignments transport certificates of simultaneous rotation. -/

import Halving.CodesSeal
import Halving.CodesCovariance

/-!
# Moving a certificate of simultaneous rotation

The new names are rotated in the reference coordinates. The computation
takes place on individual partial assignments, using no filters.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v d g

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ} {m : ℕ}
variable {D : Type d} [PartialOrder D] {G : Type g} [Group G]
variable {L : Set I} {R : Layout h t L G D} {J J' : Set D}
variable {N : Type v} [AddAction (Rotation h) N]

namespace Reference

variable (c : Reference R m) (k : R.Place J J') (p : R.Place c.ideal J)

/-- The transported placement. -/
def nextPlace : R.Place c.ideal J' := R.rename.relabel c.ideal k p

theorem next_term (j : ℕ) :
    c.atIndex (c.nextPlace k p) j = R.act k.val (c.atIndex p j) := by
  change R.act (k.val * p.val) (c.chain.seq j) = _
  rw [map_mul]
  rfl

theorem next_above (s : D) :
    R.act k.val s ∈ c.above (c.nextPlace k p) ↔ s ∈ c.above p := by
  simp only [above, Set.mem_ofPred_eq, next_term, (R.act k.val).le_iff_le]
  exact and_congr (k.property s) Iff.rfl

/-- The rotation of the new reference representatives. -/
def twist (g : Rotation h) (j : ℕ) : Rotation h :=
  restrict (c.W j) (pull (R.perm (k.val * p.val)) g)

theorem moved_bits (g : Rotation h) (b : Cut ↪ B) (a : Labels I S B) (α : Cut) (s : D) :
    R.truncated b (moveLabels (Motion.spin t g * R.perm k.val) a) α (R.act k.val s) =
      R.truncated b a α s := by
  funext β
  exact congrFun (R.rootBits_move (along b a) k.val g s) β.val

variable {c p} {b : Cut ↪ B} {d : SumData h t B}
variable {x y : ℕ → N} {z : Code h m N}

/-- All completions of the transported assignment give the same old code. -/
theorem Records.move (g : Rotation h) (H : c.Records b d p x y z) :
    c.Records b (Motion.sumAction h t B (Motion.spin t g * R.perm k.val) d)
      (c.nextPlace k p) (fun j => c.twist k p g j +ᵥ x j)
        (fun j => c.twist k p g j +ᵥ y j) z := by
  intro a' f' hf'
  obtain ⟨a, f, hf, rfl, rfl⟩ := Fills.pullback _ hf'
  obtain ⟨inj, roots, cells⟩ := H _ _ hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs u hu eq
    obtain ⟨s, rfl⟩ := (R.act k.val).surjective s
    obtain ⟨u, rfl⟩ := (R.act k.val).surjective u
    rw [moved_bits, moved_bits] at eq
    exact congrArg (R.act k.val) (inj ((c.next_above k p s).mp hs)
      ((c.next_above k p u).mp hu) eq)
  · intro j
    rw [c.next_term, moved_bits, roots]
  · intro j
    rw [cells]
    symm
    apply record_shift (on_restrict _ _)
    intro i hi
    rw [restrict_mem _ hi]
    exact c.column_shift f k.val p.val g j i

end Reference
end
end Halving.Codes
