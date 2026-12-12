/- Paper reference: Halving-and-doubling.latex, §8.
Forced infinitude is characterized by the absence of finite name covers after
strengthening. -/

import Halving.InfinityBasic
import OAI.SetTheory.PartitionConsistency.Forcing.HalvingTools

/-!
# Forcing the Kuratowski test for infinitude

Below a condition, `X` is forced infinite precisely when no stronger
condition admits a finite list of HS names covering its members. The
list can have repetitions or extraneous entries. Coverage means that
each member can be identified with a list entry after strengthening.

For the reverse implication, the literal finite lists of children of
`X` give a small family. Their ranges form one HS name with the same
support as `X`. The argument requires neither a largest condition nor
a smallness assumption on the symmetry group.
-/

open OAI.PartitionConsistency
open OAI.PartitionConsistency.SetForcingNames

namespace Halving

universe u v w t

variable {P : Type w} [Preorder P] {Γ : Type v} [Group Γ]
  (S : SymmetricSystem.{u} P Γ)

namespace Kuratowski

open ForcingQuotient.AtomicData

/-- The two implications defining `Z = Y ∪ {x}` in the forcing relation. -/
private def Adjoin (p : P) (Y x Z : S.Name) : Prop :=
  ∀ z : S.Name,
    (∀ r, r ≤ p → S.atomic.MemF r z Z →
      ∀ q, q ≤ r → ∃ s, s ≤ q ∧ (S.atomic.MemF s z Y ∨ S.atomic.EqF s z x)) ∧
    (∀ r, r ≤ p →
      (∀ q, q ≤ r → ∃ s, s ≤ q ∧ (S.atomic.MemF s z Y ∨ S.atomic.EqF s z x)) →
      S.atomic.MemF r z Z)

private def Closed (p : P) (X U : S.Name) : Prop :=
  ∀ Y x : S.Name, ∀ q, q ≤ p → S.atomic.MemF q Y U ∧ S.atomic.MemF q x X →
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ Z : S.Name, S.atomic.MemF s Z U ∧ Adjoin S s Y x Z

private theorem unfold_infiniteSet (p : P) (X : S.Name) :
    S.Forces ![X] p infiniteSet ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ U : S.Name,
        (∀ s, s ≤ r → ∃ t, t ≤ s ∧ ∃ Y : S.Name,
          S.atomic.MemF t Y U ∧ ∀ z : S.Name, ∀ b, b ≤ t → ¬ S.atomic.MemF b z Y) ∧
        Closed S r X U ∧ ∀ s, s ≤ r → ¬ S.atomic.MemF s X U := by
  simp only [SymmetricSystem.Forces, infiniteSet, SetLanguage.empty,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_neg S.atomic_regular, S.atomic.forceFormula_imp S.atomic_regular,
    Formula.iff, forceFormula_conj, forceFormula_ex, forceFormula_disj, forceFormula_mem,
    forceFormula_equal]
  rfl

/-- Starting with a member of the family contained in `X`, consider finitely
many candidate names. At a stronger condition one member of the family
contains every one of the candidates that belongs to `X` there or later. -/
private theorem extend {ι : Type t} (f : ι → S.Name) {p : P} {X U Y : S.Name}
    (hc : Closed S p X U) (hY : S.atomic.MemF p Y U) (hsub : S.SubsetF p Y X)
    (a : Finset ι) :
    ∃ q, q ≤ p ∧ ∃ Z : S.Name, S.atomic.MemF q Z U ∧ S.SubsetF q Z X ∧
      ∀ i ∈ a, ∀ r, r ≤ q → S.atomic.MemF r (f i) X → S.atomic.MemF r (f i) Z := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, Y, hY, hsub, by simp⟩
  | @insert i a _ ih =>
    obtain ⟨q, hqp, W, hW, hsubW, hw⟩ := ih
    by_cases hi : ∃ r, r ≤ q ∧ S.atomic.MemF r (f i) X
    · obtain ⟨r, hrq, hi⟩ := hi
      obtain ⟨s, hsr, Z, hZ, hadj⟩ :=
        hc W (f i) r (hrq.trans hqp) ⟨S.atomic.mem_mono hrq hW, hi⟩ r le_rfl
      refine ⟨s, hsr.trans (hrq.trans hqp), Z, hZ, ?_, ?_⟩
      · intro z t hts hz
        apply S.atomic_regular.2
        intro b hbt
        obtain ⟨c, hcb, hmem | heq⟩ := (hadj z).1 t hts hz b hbt
        · exact ⟨c, hcb, hsubW z c (hcb.trans (hbt.trans (hts.trans (hsr.trans hrq)))) hmem⟩
        · exact ⟨c, hcb, (S.atomic.mem_congr heq (S.atomic.eq_refl c X)).mpr
            (S.atomic.mem_mono (hcb.trans (hbt.trans (hts.trans hsr))) hi)⟩
      · intro j hj t hts hjX
        apply (hadj (f j)).2 t hts
        intro b hbt
        refine ⟨b, le_rfl, ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr (S.atomic.eq_refl _ _)
        · exact Or.inl (S.atomic.mem_mono hbt (hw j hj t (hts.trans (hsr.trans hrq)) hjX))
    · refine ⟨q, hqp, W, hW, hsubW, ?_⟩
      intro j hj r hrq hjX
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hi ⟨r, hrq, hjX⟩).elim
      · exact hw j hj r hrq hjX

end Kuratowski

open Kuratowski

/-- Even a finite list with repeated or extraneous entries is enough to
contradict infinitude, if every member is locally equal to a list entry. -/
theorem not_forces_infiniteSet_of_cover {p : P} {X : S.Name} {ι : Type t} [Finite ι]
    (f : ι → S.Name)
    (hcov : ∀ y : S.Name, ∀ q, q ≤ p → S.atomic.MemF q y X →
      ∃ r, r ≤ q ∧ ∃ i, S.atomic.EqF r y (f i)) :
    ¬ S.Forces ![X] p infiniteSet := by
  classical
  let := Fintype.ofFinite ι
  intro hinf
  obtain ⟨q, hqp, U, hzero, hc, homit⟩ :=
    (unfold_infiniteSet S p X).mp hinf p le_rfl
  obtain ⟨r, hrq, Y, hY, hnone⟩ := hzero q le_rfl
  have hc' : Closed S r X U := fun W x s hsr => hc W x s (hsr.trans hrq)
  have hsub : S.SubsetF r Y X := fun z s hsr hz => (hnone z s hsr hz).elim
  obtain ⟨s, hsr, Z, hZ, hsubZ, hcand⟩ := extend S f hc' hY hsub Finset.univ
  have heq : S.atomic.EqF s Z X := by
    apply S.eq_of_same_members
    intro z t hts
    refine ⟨hsubZ z t hts, ?_⟩
    intro hz
    apply S.atomic_regular.2
    intro b hbt
    have hbs := hbt.trans hts
    have hbp := hbs.trans (hsr.trans (hrq.trans hqp))
    obtain ⟨c, hcb, i, he⟩ := hcov z b hbp (S.atomic.mem_mono hbt hz)
    have hi := (S.atomic.mem_congr he (S.atomic.eq_refl c X)).mp
      (S.atomic.mem_mono (hcb.trans hbt) hz)
    exact ⟨c, hcb, (S.atomic.mem_congr he (S.atomic.eq_refl c Z)).mpr
      (hcand i (Finset.mem_univ i) c (hcb.trans hbs) hi)⟩
  exact homit s (hsr.trans hrq) ((S.atomic.mem_congr heq (S.atomic.eq_refl s U)).mp hZ)

namespace Kuratowski

/-- All entries are present at every condition. -/
private noncomputable def tupleRange {n : ℕ} (v : Fin n → S.Name) : S.Name :=
  S.collect v (fun _ _ => True) (S.tupleStabilizer v) (S.tupleStabilizer_mem v)
    (fun g hg i _ _ => ⟨i, ((S.mem_tupleStabilizer v g).mp hg i).symm, trivial⟩)

private theorem mem_tupleRange {n : ℕ} (v : Fin n → S.Name) (y : S.Name) (p : P) :
    S.atomic.MemF p y (tupleRange S v) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, S.atomic.EqF r y (v i) := by
  rw [tupleRange, S.mem_collect]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, i, _, _, _, heq⟩ := h q hqp
    exact ⟨r, hrq, i, heq⟩
  · intro h q hqp
    obtain ⟨r, hrq, i, heq⟩ := h q hqp
    exact ⟨r, hrq, i, r, trivial, le_rfl, heq⟩

private theorem tupleRange_move {n : ℕ} (v : Fin n → S.Name) (g : Γ) :
    tupleRange S (fun i => g • v i) = g • tupleRange S v := by
  apply SymmetricSystem.Name.ext
  change S.collectRaw (fun i => g • v i) (fun _ _ => True) =
    mapConditions (S.action.actCode g) (S.collectRaw v (fun _ _ => True))
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i, p, _, rfl⟩ := (S.mem_collectRaw _ _ _).mp hz
    apply mem_mapConditions_iff.mpr
    refine ⟨(v i).raw, S.code ((S.move g).symm p), ?_, ?_⟩
    · exact (S.edge_collectRaw _ _ _ _).mpr ⟨i, _, trivial, rfl, rfl⟩
    · rw [S.actCode_code, OrderIso.apply_symm_apply]
      rfl
  · intro hz
    obtain ⟨y, c, he, rfl⟩ := mem_mapConditions_iff.mp hz
    obtain ⟨i, p, _, rfl, rfl⟩ := (S.edge_collectRaw _ _ _ _).mp he
    rw [S.actCode_code]
    exact (S.edge_collectRaw _ _ _ _).mpr ⟨i, _, trivial, rfl, rfl⟩

private theorem adjoin_cons {n : ℕ} {v : Fin n → S.Name} {Y x x' : S.Name} {p : P}
    (hY : S.atomic.EqF p Y (tupleRange S v)) (hx : S.atomic.EqF p x x') :
    Adjoin S p Y x (tupleRange S (Fin.cons x' v)) := by
  intro z
  constructor
  · intro r hrp hz q hqr
    obtain ⟨s, hsq, i, he⟩ := (mem_tupleRange S _ _ _).mp hz q hqr
    have hsp := hsq.trans (hqr.trans hrp)
    refine ⟨s, hsq, ?_⟩
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at he
      exact Or.inr (S.atomic.eq_trans he (S.atomic.eq_symm (S.atomic.eq_mono hsp hx)))
    | succ i =>
      rw [Fin.cons_succ] at he
      apply Or.inl
      apply (S.atomic.mem_congr (S.atomic.eq_refl s z) (S.atomic.eq_mono hsp hY)).mpr
      exact (mem_tupleRange S v z s).mpr
        fun t hts => ⟨t, le_rfl, i, S.atomic.eq_mono hts he⟩
  · intro r hrp hz
    apply (mem_tupleRange S _ _ _).mpr
    intro q hqr
    obtain ⟨s, hsq, hs | hs⟩ := hz q hqr
    · have hs' := (S.atomic.mem_congr (S.atomic.eq_refl s z)
        (S.atomic.eq_mono (hsq.trans (hqr.trans hrp)) hY)).mp hs
      obtain ⟨t, hts, i, he⟩ := (mem_tupleRange S _ _ _).mp hs' s le_rfl
      exact ⟨t, hts.trans hsq, i.succ, by simpa only [Fin.cons_succ] using he⟩
    · refine ⟨s, hsq, 0, ?_⟩
      rw [Fin.cons_zero]
      exact S.atomic.eq_trans hs (S.atomic.eq_mono (hsq.trans (hqr.trans hrp)) hx)

/-- Tuples of literal children are small even when the class of HS names is large. -/
private abbrev Tuples (X : S.Name) := Σ n : ℕ, Fin n → Edges X.raw

private def entries (X : S.Name) (a : Tuples S X) : Fin a.1 → S.Name :=
  fun i => X.child (a.2 i).property

/-- It suffices to collect ranges of potential children, including inactive
entries. Every member of `X` can locally be represented by such a child. -/
private noncomputable def ranges (X : S.Name) : S.Name :=
  S.collect (fun a : Tuples S X => tupleRange S (entries S X a)) (fun _ _ => True)
    (MulAction.stabilizer Γ X.val) X.hs.symmetric (by
      rintro g hg ⟨n, v⟩ p _
      have hX : g • X = X := Subtype.ext hg
      have hf (i : Fin n) : ∃ j : Edges X.raw, X.child j.property = g • X.child (v i).property := by
        have h := S.entry_permute g X (v i)
        rw [hX] at h
        exact h
      choose w hw using hf
      refine ⟨⟨n, w⟩, ?_, trivial⟩
      exact (congrArg (tupleRange S) (funext hw)).trans
        (tupleRange_move S (fun i => X.child (v i).property) g))

private theorem mem_ranges (X Y : S.Name) (p : P) :
    S.atomic.MemF p Y (ranges S X) ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧
      ∃ a : Tuples S X, S.atomic.EqF r Y (tupleRange S (entries S X a)) := by
  erw [ranges, S.mem_collect]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, i, _, _, _, heq⟩ := h q hqp
    exact ⟨r, hrq, i, heq⟩
  · intro h q hqp
    obtain ⟨r, hrq, i, heq⟩ := h q hqp
    exact ⟨r, hrq, i, r, trivial, le_rfl, heq⟩

private theorem range_mem (X : S.Name) (a : Tuples S X) (p : P) :
    S.atomic.MemF p (tupleRange S (entries S X a)) (ranges S X) :=
  (mem_ranges S _ _ _).mpr fun q _ => ⟨q, le_rfl, a, S.atomic.eq_refl _ _⟩

private theorem closed_ranges (X : S.Name) (p : P) : Closed S p X (ranges S X) := by
  rintro Y x q _ ⟨hY, hx⟩ r hrq
  obtain ⟨s, hsr, a, ha⟩ := (mem_ranges S _ _ _).mp hY r hrq
  obtain ⟨t, hts, x', c, he, _, heq⟩ := (S.mem_iff.mp hx) s (hsr.trans hrq)
  let e : Edges X.raw := ⟨(x'.raw, S.code c), he⟩
  let b : Tuples S X := ⟨a.1 + 1, Fin.cons e a.2⟩
  have hb : entries S X b = Fin.cons x' (entries S X a) := by
    funext i
    cases i using Fin.cases <;> simp only [entries, b, Fin.cons_zero, Fin.cons_succ]
    exact SymmetricSystem.Name.ext rfl
  refine ⟨t, hts.trans hsr, _, range_mem S X b t, ?_⟩
  rw [hb]
  exact adjoin_cons S (S.atomic.eq_mono hts ha) heq

end Kuratowski

/-- The forcing criterion for ordinary infinitude. There is no finite
cover by names at any stronger condition, even allowing a further
strengthening to identify each member with a covering name. -/
theorem forces_infiniteSet_iff (p : P) (X : S.Name) :
    S.Forces ![X] p infiniteSet ↔
      ∀ q, q ≤ p → ∀ m (f : Fin m → S.Name),
        ¬ (∀ y : S.Name, ∀ r, r ≤ q → S.atomic.MemF r y X →
          ∃ s, s ≤ r ∧ ∃ i, S.atomic.EqF s y (f i)) := by
  constructor
  · intro hi q hqp m f hcov
    exact not_forces_infiniteSet_of_cover S f hcov (S.atomic.forceFormula_mono hqp hi)
  · intro hn
    apply (unfold_infiniteSet S p X).mpr
    intro q hqp
    refine ⟨q, le_rfl, ranges S X, ?_, closed_ranges S X q, ?_⟩
    · intro r _
      let a : Tuples S X := ⟨0, Fin.elim0⟩
      refine ⟨r, le_rfl, _, range_mem S X a r, ?_⟩
      intro z t _ hz
      obtain ⟨_, _, i, _⟩ := (mem_tupleRange S _ _ _).mp hz t le_rfl
      exact Fin.elim0 i
    · intro r hrq hr
      obtain ⟨s, hsr, a, ha⟩ := (mem_ranges S _ _ _).mp hr r le_rfl
      apply hn s (hsr.trans (hrq.trans hqp)) a.1 (entries S X a)
      intro y t hts hy
      have hmem := (S.atomic.mem_congr (S.atomic.eq_refl t y) (S.atomic.eq_mono hts ha)).mp hy
      exact (mem_tupleRange S _ _ _).mp hmem t le_rfl

/-- An external sequence of HS names forced to be pairwise distinct
members suffices. The sequence itself need not admit an HS name. -/
theorem forces_infiniteSet_of_seq {p : P} {X : S.Name} (f : ℕ → S.Name)
    (hm : ∀ n, S.atomic.MemF p (f n) X)
    (hd : ∀ q, q ≤ p → ∀ i j, S.atomic.EqF q (f i) (f j) → i = j) :
    S.Forces ![X] p infiniteSet := by
  apply (forces_infiniteSet_iff S p X).mpr
  intro q hqp m v hcov
  -- Decide simultaneously only finitely many hits in the alleged cover.
  have hits (a : Finset ℕ) : ∃ r, r ≤ q ∧
      ∀ n ∈ a, ∃ i, S.atomic.EqF r (f n) (v i) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨q, le_rfl, by simp⟩
    | @insert n a _ ih =>
      obtain ⟨r, hrq, hr⟩ := ih
      obtain ⟨s, hsr, i, hi⟩ :=
        hcov (f n) r hrq (S.atomic.mem_mono (hrq.trans hqp) (hm n))
      refine ⟨s, hsr.trans hrq, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨i, hi⟩
      · obtain ⟨j, hj⟩ := hr k hk
        exact ⟨j, S.atomic.eq_mono hsr hj⟩
  obtain ⟨r, hrq, hr⟩ := hits (Finset.range (m + 1))
  choose g hg using fun i : Fin (m + 1) => hr i.val (Finset.mem_range.mpr i.isLt)
  have hginj : Function.Injective g := by
    intro i j hij
    have hi := hg i
    rw [hij] at hi
    exact Fin.ext (hd r (hrq.trans hqp) i j (S.atomic.eq_trans hi (S.atomic.eq_symm (hg j))))
  have hle := Fintype.card_le_of_injective g hginj
  simp at hle

end Halving
