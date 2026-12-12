/- Paper reference: Halving-and-doubling.latex, §3.
Exceptional sites determine the action of finitely supported rotations. -/

import Halving.SupportMotion

/-!
# Intrinsic exceptional sites

Only finitely supported rotations act, so the sites at which a single
rotation can change an object determine the full rotation action on it.
This also works after restricting rotations to a prescribed set of indices.
-/

namespace Halving.Support

noncomputable section
universe u v
variable {I : Type u} {h : I → ℕ} {W : Set I}

/-- The direct-sum projection onto the indices in a set. -/
def restrict (W : Set I) (g : Rotation h) : Rotation h := by
  classical
  exact DFinsupp.filter (· ∈ W) g

theorem restrict_mem (g : Rotation h) {i : I} (hi : i ∈ W) :
    restrict W g i = g i := by classical exact DFinsupp.filter_apply_pos _ hi

theorem restrict_notMem (g : Rotation h) {i : I} (hi : i ∉ W) :
    restrict W g i = 0 := by classical exact DFinsupp.filter_apply_neg _ hi

/-- The exceptional set uses the object itself, independent of a chosen support. -/
def exceptional (h : I → ℕ) (W : Set I) {N : Type v} [AddAction (Rotation h) N] (n : N) :
    Set I := {i | i ∈ W ∧ ∃ a : Rotation h, (∀ j, j ≠ i → a j = 0) ∧ a +ᵥ n ≠ n}

variable {N : Type v} [AddAction (Rotation h) N] {n : N}

theorem exceptional_subset (h : I → ℕ) (W : Set I) [AddAction (Rotation h) N] (n : N) :
    exceptional h W n ⊆ W := fun _ hi => hi.1

theorem exceptional_vadd (h : I → ℕ) (W : Set I) [AddAction (Rotation h) N]
    (g : Rotation h) (n : N) :
    exceptional h W (g +ᵥ n) = exceptional h W n := by
  have he (a : Rotation h) : a +ᵥ g +ᵥ n = g +ᵥ n ↔ a +ᵥ n = n := by
    rw [vadd_vadd, add_comm, add_vadd, vadd_left_cancel_iff]
  ext i
  simp only [exceptional, Set.mem_ofPred_eq, Ne, he]

theorem exceptional_subset_of_fixed {L : Set I}
    (hf : ∀ a : Rotation h, (∀ i ∈ L, a i = 0) → a +ᵥ n = n) :
    exceptional h W n ⊆ L := by
  rintro i ⟨_, a, ha, hne⟩
  by_contra hi
  exact hne (hf a (fun j hj => ha j (fun e => hi (e ▸ hj))))

theorem exceptional_countable {L : Set I} (hL : L.Countable)
    (hf : ∀ a : Rotation h, (∀ i ∈ L, a i = 0) → a +ᵥ n = n) :
    (exceptional h W n).Countable := hL.mono (exceptional_subset_of_fixed hf)

theorem vadd_eq_of_vanish {g : Rotation h}
    (hg : ∀ i ∉ W, g i = 0) (hz : ∀ i ∈ exceptional h W n, g i = 0) :
    g +ᵥ n = n := by
  classical
  induction g using DFinsupp.induction with
  | h0 => exact zero_vadd _ _
  | ha i b a hai hb ih =>
    have hne : (DFinsupp.single i b + a : Rotation h) i ≠ 0 := by simpa [hai] using hb
    have hi : i ∈ W := by_contra (fun hm => hne (hg i hm))
    have hx : i ∉ exceptional h W n := fun hm => hne (hz i hm)
    have hf : (DFinsupp.single i b : Rotation h) +ᵥ n = n := by
      by_contra hn
      exact hx ⟨hi, _, fun j hj => DFinsupp.single_eq_of_ne hj, hn⟩
    rw [add_vadd, ih, hf]
    · intro j hj
      have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
      simpa [DFinsupp.single_eq_of_ne hji] using hg j hj
    · intro j hj
      have hji : j ≠ i := fun e => hx (e ▸ hj)
      simpa [DFinsupp.single_eq_of_ne hji] using hz j hj

theorem vadd_eq_of_agree {g k : Rotation h}
    (hg : ∀ i ∉ W, g i = 0) (hk : ∀ i ∉ W, k i = 0)
    (ha : ∀ i ∈ exceptional h W n, g i = k i) : g +ᵥ n = k +ᵥ n := by
  have hd : (g - k) +ᵥ n = n := by
    apply vadd_eq_of_vanish (W := W)
    · intro i hi; simp [hg i hi, hk i hi]
    · intro i hi; simp [ha i hi]
  calc
    g +ᵥ n = (k + (g - k)) +ᵥ n := by rw [add_comm k, sub_add_cancel]
    _ = k +ᵥ n := by rw [add_vadd, hd]

theorem restrict_exceptional_vadd {g : Rotation h} (n : N)
    (hg : ∀ i ∉ W, g i = 0) :
    restrict (exceptional h W n) g +ᵥ n = g +ᵥ n :=
  vadd_eq_of_agree (W := W)
    (fun _ hi => restrict_notMem _ (fun he => hi (exceptional_subset h W n he)))
    hg (fun _ hi => restrict_mem _ hi)

end
end Halving.Support
