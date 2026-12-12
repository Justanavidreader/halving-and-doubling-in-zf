/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
The diagram lemma is packaged with continuum-sized construction and its CH specialization. -/

import Halving.DiagramsSteps
import Halving.DiagramsScheduleMerge
import Halving.DiagramsScheduleProfiles

/-!
# Existence of the diagram geometry

This packages the four conclusions of the diagram lemma for the poset
and copying arguments. Levels are indexed starting at zero. The abstract
category already carries left cancellation, nonincrease of levels and
the identity condition. The construction works at the initial ordinal of
the continuum. Under CH its size and the multiplicity of the inserted
copies are exactly those of the first uncountable ordinal.
-/

namespace Halving.Diagrams

open Cardinal

namespace Levels

/-- The size-independent properties used by labelled diagrams. The strict
drop may be any arrow of the indicated type. -/
structure DiagramLaws (C : Levels.{0}) (I : Type) : Prop where
  joins : C.HasJoins
  merges : C.HasMergers
  many : C.ManyArrows
  thin : C.Thin
  drops : ∀ k, Nonempty (C.Hom (k+1) k)
  copies : ∀ {H k} (a : C.Hom H (k+1)) (e : C.Hom (k+1) k) (U : Set (C.Arrow H)),
    U.Nonempty → DirectedOn (· ≤ ·) U → IsLowerSet U →
    (∀ x ∈ U, x ≤ Arrow.mk (k+1) a) → (∀ x ∈ U, x.dst = H) →
    ∃ m : I → C.Hom H H, Function.Injective m ∧
      (∀ i, C.mul (m i) (C.mul a e) = C.mul a e) ∧
      (∀ i, {x | x ≤ (Arrow.mk H (m i) : C.Arrow H)} ∩
        {x | x ≤ Arrow.mk (k+1) a} = U) ∧
      (∀ i x, x ≤ Arrow.mk (k+1) a → x ∉ U →
        Joins x (Arrow.mk H (m i)) (Arrow.mk k (C.mul a e))) ∧
      ∀ i j, i ≠ j → Joins (Arrow.mk H (m i)) (Arrow.mk H (m j))
        (Arrow.mk k (C.mul a e))

theorem DiagramLaws.countable_loops {I : Type} {C : Levels.{0}} (D : C.DiagramLaws I)
    {H} {a : C.Arrow H} {U : Set (C.Arrow H)} (directed : DirectedOn (· ≤ ·) U)
    (bounded : ∀ x ∈ U, x ≤ a) (loops : ∀ x ∈ U, x.dst = H) : U.Countable := by
  apply D.thin a U bounded
  intro x hx y hy
  obtain ⟨w, hw, hxw, hyw⟩ := directed _ hx _ hy
  exact ⟨w, hxw, hyw, loops w hw⟩

theorem DiagramLaws.loop_prefixes {I : Type} {C : Levels.{0}} (D : C.DiagramLaws I)
    {H} (x : C.Hom H H) : {y : C.Arrow H | y ≤ Arrow.mk H x}.Countable :=
  D.thin (Arrow.mk H x) _ (fun _ h => h) (fun _ hx _ hy => ⟨_, hx, hy, rfl⟩)

theorem Chart.total_bound {I : Type} [LinearOrder I] (S : Schedule I) (A : Chart I) :
    #(Σ h, A.C.Arrow h) ≤ 𝔠 := by
  let f (x : Σ h, A.C.Arrow h) := (x.1, x.2.dst, A.slot x.2.val)
  have inj : Function.Injective f := by
    rintro ⟨h, i, u⟩ ⟨k, j, v⟩ he
    have hk : h = k := congrArg Prod.fst he
    subst k
    have ij : i = j := congrArg (fun z => z.2.1) he
    subst j
    have uv : u = v := A.inj (congrArg (fun z => z.2.2) he)
    subst v
    rfl
  apply (mk_le_of_injective inj).trans
  simp only [mk_prod, lift_id, mk_nat, S.slot_card,
    mul_eq_right aleph0_le_continuum aleph0_le_continuum aleph0_ne_zero]
  exact le_rfl

theorem Chart.diagram_laws {I : Type} [LinearOrder I] [WellFoundedLT I]
    (S : Schedule I) {A : Chart I} (reg : A.Regular) (rec : A.Recurrent) :
    A.C.DiagramLaws I where
  joins := A.joins
  merges := HasFinMergers.hasMergers (rec.hasFinMergers S)
  many := rec.manyArrows S
  thin := reg.thin
  drops := A.drops
  copies := by
    intro H k a e U ne dir lower bounded loops
    obtain ⟨m, fixes, profile, outside, pair⟩ := rec.copies S reg a e U ne dir lower bounded loops
    refine ⟨m, ?_, fixes, profile, outside, pair⟩
    intro i j he
    by_contra hne
    have h := pair i j hne
    rw [he] at h
    have b := h.least le_rfl le_rfl
    obtain ⟨u, _⟩ := b
    exact (lt_of_lt_of_le (Nat.lt_succ_self k) (A.C.down a)).not_ge (A.C.down u)

end Levels

/-- The unbounded-stage version, with no cardinal-arithmetic hypothesis. -/
theorem diagram_geometry :
    ∃ C : Levels.{0}, C.DiagramLaws Schedule.BigStage ∧ #(Σ h, C.Arrow h) ≤ 𝔠 ∧
      (∀ h, #(C.Arrow h) ≤ 𝔠) ∧ (∀ {H k}, k < H → #(C.Hom H k) = 𝔠) := by
  obtain ⟨A, reg, rec⟩ := Levels.Chart.exists_recurrent Schedule.general
  exact ⟨A.C, Levels.Chart.diagram_laws Schedule.general reg rec,
    Levels.Chart.total_bound Schedule.general A, Levels.Chart.arrow_bound Schedule.general A,
    fun hk => le_antisymm (A.hom_bound Schedule.general _ _)
      (rec.continuum_manyArrows Schedule.general hk)⟩

/-- The diagram lemma at the cardinalities used for the forcing. -/
theorem diagram_lemma (ch : Cardinal.continuum.{0} = ℵ₁) :
    ∃ C : Levels.{0}, C.DiagramLaws Schedule.Stage ∧ C.SmallArrows ∧
      #(Σ h, C.Arrow h) ≤ ℵ₁ ∧ (∀ {H k}, k < H → #(C.Hom H k) = ℵ₁) := by
  let S := Schedule.underCH ch
  obtain ⟨A, reg, rec⟩ := Levels.Chart.exists_recurrent S
  refine ⟨A.C, Levels.Chart.diagram_laws S reg rec, A.smallArrows S ch.le,
    (A.total_bound S).trans_eq ch, ?_⟩
  intro H k h
  exact le_antisymm ((A.hom_bound S H k).trans_eq ch) (rec.manyArrows S h)

end Halving.Diagrams
