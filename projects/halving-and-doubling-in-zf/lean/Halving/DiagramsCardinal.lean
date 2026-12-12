/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Slot and finite-word codes bound the sizes of successor constructions. -/

import Halving.DiagramsChart
import Halving.DiagramsScheduleCodes
import Halving.DiagramsMerge

/-!
# Cardinal bounds at the two successor constructions

The original arrows have slot codes. Prefix letters and the common positions of
a merger are quotients of tagged old arrows. Finite words over the letters still
have cardinality at most continuum, independently of CH.
-/

namespace Halving.Diagrams.Levels.Chart

open Cardinal

variable {I : Type} [LinearOrder I] (S : Schedule I) (A : Chart I)

include S

theorem hom_bound (i j : ℕ) : #(A.C.Hom i j) ≤ 𝔠 :=
  (mk_le_of_injective A.inj).trans S.slot_card.le

/-- Encode a position by its destination and the assigned slot. -/
theorem arrow_bound (i : ℕ) : #(A.C.Arrow i) ≤ 𝔠 := by
  let f (x : A.C.Arrow i) := (x.dst, A.slot x.val)
  have inj : Function.Injective f := by
    rintro ⟨j, x⟩ ⟨k, y⟩ e
    have h : j = k := congrArg Prod.fst e
    subst k
    exact congrArg (Arrow.mk j) (A.inj (congrArg Prod.snd e))
  apply (mk_le_of_injective inj).trans
  simp only [mk_prod, lift_id, mk_nat, S.slot_card]
  exact mul_le_of_le aleph0_le_continuum aleph0_le_continuum le_rfl

theorem smallArrows (ch : Cardinal.continuum.{0} ≤ ℵ₁) : A.C.SmallArrows :=
  fun i => (arrow_bound S A i).trans ch

omit S in
private theorem toCodes {X : Type} (h : #X ≤ 𝔠) : Nonempty (X ↪ (ℕ → ℕ)) := by
  apply (le_def _ _).mp
  simpa only [mk_arrow, lift_id, mk_nat, aleph0_power_aleph0] using h

variable {H k : ℕ} {a : A.C.Hom H (k + 1)}

theorem expanded_codes (P : Path a) (e : A.C.Hom (k + 1) k) (i j : ℕ) :
    Nonempty (((P.expanded e).Hom i j) ↪ (ℕ → ℕ)) := by
  have letters (n : ℕ) : #(P.Letter n) ≤ 𝔠 := by
    apply mk_quotient_le.trans
    simp only [mk_prod, lift_id, mk_nat]
    exact mul_le_of_le aleph0_le_continuum aleph0_le_continuum (hom_bound S A _ _)
  have strings := (mk_list_le_max (P.Letter H)).trans
    (max_le aleph0_le_continuum (letters H))
  let f : A.C.Hom i j ⊕ (P.Letter i × (List (P.Letter H) × A.C.Hom H j)) → P.Raw i j :=
    Sum.elim Path.Raw.old (fun p => Path.Raw.cons p.1 (Path.Raw.unpack p.2))
  have surj : Function.Surjective f := by
    intro w
    cases w with
    | old u => exact ⟨Sum.inl u, rfl⟩
    | cons s y =>
      obtain ⟨p, rfl⟩ := Path.Raw.unpack_surjective y
      exact ⟨Sum.inr (s, p), rfl⟩
  apply toCodes
  apply (mk_subtype_le (fun w : P.Raw i j => w.reduced e)).trans
  apply (mk_le_of_surjective surj).trans
  simp only [mk_prod, mk_sum, lift_id]
  exact add_le_of_le aleph0_le_continuum (hom_bound S A i j)
    (mul_le_of_le aleph0_le_continuum (letters i)
      (mul_le_of_le aleph0_le_continuum strings (hom_bound S A H j)))

theorem merged_codes {J : Type} [Countable J] {q : J → ℕ} (P : A.C.Plan q)
    (high : ∀ i, q i < H) (i j : ℕ) :
    Nonempty (((P.merged high).Hom i j) ↪ (ℕ → ℕ)) := by
  have spots : #(P.Spot j) ≤ 𝔠 := by
    apply mk_quotient_le.trans
    let f (x : A.C.Tagged q j) := (x.1, A.slot x.2)
    have inj : Function.Injective f := by
      rintro ⟨i, x⟩ ⟨k, y⟩ e
      have h : i = k := congrArg Prod.fst e
      subst k
      exact congrArg (Sigma.mk i) (A.inj (congrArg Prod.snd e))
    apply (mk_le_of_injective inj).trans
    simp only [mk_prod, lift_id, S.slot_card]
    exact mul_le_of_le aleph0_le_continuum
      ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum) le_rfl
  let f : A.C.Hom i j ⊕ (A.C.Hom i H × P.Spot j) → P.Form H i j :=
    Sum.elim Plan.Form.old (fun p => Plan.Form.fresh p.1 p.2)
  have surj : Function.Surjective f := by
    intro w
    cases w with
    | old u => exact ⟨Sum.inl u, rfl⟩
    | fresh x s => exact ⟨Sum.inr (x, s), rfl⟩
  apply toCodes
  apply (mk_le_of_surjective surj).trans
  simp only [mk_prod, mk_sum, lift_id]
  exact add_le_of_le aleph0_le_continuum (hom_bound S A i j)
    (mul_le_of_le aleph0_le_continuum (hom_bound S A i H) spots)

end Halving.Diagrams.Levels.Chart
