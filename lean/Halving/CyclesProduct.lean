/- Paper reference: Halving-and-doubling.latex, §3.
Fresh bits distinguish labels and fresh markers prescribe residues in the product forcing. -/

import Halving.CyclesNames
import Halving.SupportAction

/-!
# Coordinates in the actual product forcing

The first factor consists of two countable partial assignments. We construct
the labels as names for subsets of a ground ordinal code. An unused bit
separates any two labels. An unused marker at the right level gives a
specified residue. Both arguments leave the diagram coordinate untouched.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support
open scoped Cardinal

namespace Halving.Cycles

noncomputable section
universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ}
  {B D : Type u} [PartialOrder D]

private theorem set_fresh {A : Type u} {V : A → Type*} (p : PartialAssignment V)
    (a : A) (ha : p.val a = none) (k : V a) :
    ∃ q, q ≤ p ∧ q.val a = some k ∧ ∀ j, j ≠ a → q.val j = p.val j := by
  classical
  let f := Function.update p.val a (some k)
  have other (j : A) (hj : j ≠ a) : f j = p.val j := Function.update_of_ne hj _ _
  have small : Set.Countable {j | f j ≠ none} := by
    apply (p.countable_dom.insert a).mono
    intro j hj
    by_cases hja : j = a
    · exact Or.inl hja
    · exact Or.inr (fun he => hj ((other j hja).trans he))
  refine ⟨⟨f, small⟩, ?_, Function.update_self _ _ _, other⟩
  intro j b hb
  have hj : j ≠ a := by rintro rfl; simp [ha] at hb
  exact (other _ hj).trans hb

/-- Distinguish two labels by entering opposite bits at a previously unused position. -/
theorem separate_bits [Uncountable B] (p : Bits I J B) {u v : I ⊕ J} (huv : u ≠ v) :
    ∃ q, q ≤ p ∧ ∃ b, q.val (u, b) = some true ∧ q.val (v, b) = some false := by
  have small := p.countable_dom.image Prod.snd
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem (Prod.snd '' p.dom)).mp
    (fun he => Set.not_countable_univ (he ▸ (show (Prod.snd '' p.dom).Countable from small)))
  have fresh (w : I ⊕ J) : p.val (w, b) = none := by
    by_contra hne
    exact hb ⟨(w, b), hne, rfl⟩
  obtain ⟨r, hr, hru, hrs⟩ := set_fresh p (u, b) (fresh u) true
  have hne : (v, b) ≠ (u, b) := fun e => huv (congrArg Prod.fst e.symm)
  obtain ⟨q, hq, hqv, _⟩ := set_fresh r (v, b) ((hrs _ hne).trans (fresh v)) false
  exact ⟨q, hq.trans hr, b, hq _ _ hru, hqv⟩

/-- A partial incidence table can decide a particular entry. -/
theorem decide_entry (p : PartialTable h t) (i : I) (s : J) :
    ∃ q, q ≤ p ∧ ∃ k, q.val (i, s) = some k := by
  cases hp : p.val (i, s) with
  | some k => exact ⟨p, le_rfl, k, hp⟩
  | none =>
    obtain ⟨q, hq, e, _⟩ := set_fresh p (i, s) hp 0
    exact ⟨q, hq, 0, e⟩

/-- Realize a given coordinate at a fresh marker of matching height. -/
theorem realize_entry (p : PartialTable h t) (i : I)
    (many : ¬Set.Countable {s | t s = h i}) (k : C (h i)) :
    ∃ q, q ≤ p ∧ ∃ s, t s = h i ∧ q.val (i, s) = some (reduce _ _ k) := by
  have hsub : ¬ {s | t s = h i} ⊆ Prod.snd '' p.dom :=
    fun he => many ((p.countable_dom.image Prod.snd).mono he)
  obtain ⟨s, hs, hne⟩ := Set.not_subset.mp hsub
  have hf : p.val (i, s) = none := by
    by_contra hn
    exact hne ⟨(i, s), hn, rfl⟩
  obtain ⟨q, hq, e, _⟩ := set_fresh p (i, s) hf (reduce _ _ k)
  exact ⟨q, hq, s, hs, e⟩

private theorem point_open (h : I → ℕ) (t : J → ℕ) (x : Point h) :
    MulAction.stabilizer (Motion h t) x ∈ supportFilter h t := by
  refine ⟨{.inl x.1}, {x.1}, ⟨by simpa only [Cardinal.mk_singleton] using
    Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1), ⟨h x.1, ?_⟩, Set.countable_singleton _, ?_⟩, ?_⟩
  · rintro _ rfl
    exact le_rfl
  · rintro _ rfl
    trivial
  · intro g hg
    exact MulAction.mem_stabilizer_iff.mpr (hg.2 x rfl)

private theorem label_open (h : I → ℕ) (t : J → ℕ) (l : I ⊕ J) :
    fixOn h t {l} ∅ ∈ supportFilter h t := by
  refine ⟨{l}, ∅, ⟨by simpa only [Cardinal.mk_singleton] using
    Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1), ⟨level h t l, ?_⟩, Set.countable_empty,
    Set.empty_subset _⟩, le_rfl⟩
  rintro _ rfl
  exact le_rfl

/-- It is enough that the data coordinate be an equivariant projection with
the extension property. This accommodates both presentations of the product,
using two partial functions or one on their disjoint union. -/
structure Projection (B : Type u) (r : Motion h t →* (D ≃o D)) where
  data : D → DataPoset h t B
  mono : Monotone data
  lift : ∀ p a, a ≤ data p → ∃ q, q ≤ p ∧ data q = a
  move : ∀ g p, data (r g p) = Motion.dataAction h t B g (data p)

namespace Projection

variable {r : Motion h t →* (D ≃o D)} (R : Projection B r) [OrderTop D]

/-- Enumerate the bit positions by exactly the ordinals below the initial
ordinal of their cardinality. This uses ground choice only. -/
def bitIndex (B : Type u) : B ≃ Set.Iio (#B).ord :=
  (Cardinal.eq.mp (Cardinal.mk_ord_toType (#B)).symm).some.trans Ordinal.ToType.mk.symm.toEquiv

def bitCode (b : B) := (bitIndex B b).val.toZFSet

theorem bitCode_injective : Function.Injective (bitCode (B := B)) :=
  Ordinal.toZFSet_injective.comp (Subtype.val_injective.comp (bitIndex B).injective)

theorem bitCode_mem (b : B) : bitCode b ∈ (#B).ord.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (bitIndex B b).property

/-- The bit positions are represented by distinct checked ground ordinals. -/
def bit (r : Motion h t →* (D ≃o D)) (b : B) : (system r).Name :=
  SymmetricSystem.Name.check (bitCode b)

theorem permutes_label (l : I ⊕ J) (g : Motion h t) (hg : g ∈ fixOn h t {l} ∅)
    (b : B) (p : D) (hp : (R.data p).1.val (l, b) = some true) :
    ∃ c, bit r c = g • bit r b ∧
      (R.data ((system r).move g p)).1.val (l, c) = some true := by
  refine ⟨b, (SymmetricSystem.Name.smul_check _ g _).symm, ?_⟩
  have he := g.bitsAction_apply (R.data p).1 l b
  rw [hg.1 l rfl] at he
  rw [system_move, R.move]
  exact he.trans hp

/-- The Cohen label supported by the single site or marker. -/
def label (l : I ⊕ J) : (system r).Name :=
  (system r).collect (bit r) (fun b p => (R.data p).1.val (l, b) = some true)
    _ (label_open h t l) (R.permutes_label l)

theorem label_move (g : Motion h t) (l : I ⊕ J) :
    g • R.label l = R.label (g.labels l) := by
  apply SymmetricSystem.Name.ext
  refine (system r).collectRaw_move (bit r) (bit r)
    (fun b p => (R.data p).1.val (l, b) = some true)
    (fun b p => (R.data p).1.val (g.labels l, b) = some true) g (Equiv.refl B)
    (fun _ => SymmetricSystem.Name.smul_check _ g _) ?_
  intro b p
  rw [system_move, R.move]
  exact (g.bitsAction_apply (R.data p).1 l b).symm.congr_left

/-- Every label is forced to be a subset of the checked initial ordinal. -/
theorem forces_label_subset (l : I ⊕ J) :
    (system r).Forces ![R.label l, SymmetricSystem.Name.check (#B).ord.toZFSet] ⊤
      (SetLanguage.subset 0 1) := by
  simp only [SymmetricSystem.Forces, SetLanguage.subset,
    (system r).atomic.forceFormula_rename (system r).atomic_regular,
    (system r).atomic.forceFormula_all (system r).atomic_regular,
    (system r).atomic.forceFormula_imp (system r).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_mem]
  intro a p _ ha
  change (system r).atomic.MemF p a (R.label l) at ha
  erw [label, (system r).mem_collect] at ha
  apply (system r).atomic_regular.2
  intro q hq
  obtain ⟨z, hz, b, _, _, _, he⟩ := ha q hq
  exact ⟨z, hz, ((system r).atomic.mem_congr he ((system r).atomic.eq_refl z _)).mpr
    ((system r).check_mem_of_mem (bitCode_mem b) z)⟩

theorem label_distinct [Uncountable B] (p : D) (l m : I ⊕ J)
    (he : (system r).atomic.EqF p (R.label l) (R.label m)) : l = m := by
  by_contra hne
  obtain ⟨a, ha, b, hl, hm⟩ := separate_bits (R.data p).1 hne
  obtain ⟨q, hq, eq⟩ := R.lift p (a, (R.data p).2) ⟨ha, le_rfl⟩
  have hin : (system r).atomic.MemF q (bit r b) (R.label l) := by
    erw [label, (system r).mem_collect]
    refine fun z hz => ⟨z, le_rfl, b, q, ?_, hz, (system r).atomic.eq_refl z _⟩
    rw [eq]
    exact hl
  have hout := ((system r).atomic.mem_congr ((system r).atomic.eq_refl q _)
    ((system r).atomic.eq_mono hq he)).mp hin
  erw [label, (system r).mem_collect] at hout
  obtain ⟨z, hz, c, e, hc, hze, heq⟩ := hout q le_rfl
  obtain rfl : b = c := bitCode_injective (B := B) ((system r).eq_check_iff _ _ _ |>.mp heq)
  have h₁ : (R.data z).1.val (m, b) = some true := (R.mono hze).1 _ _ hc
  have h₀ : (R.data z).1.val (m, b) = some false :=
    (R.mono hz).1 _ _ (by rw [eq]; exact hm)
  exact Bool.noConfusion (Option.some.inj (h₁.symm.trans h₀))

/-- All inputs for the named cyclic witness follow from the projection. -/
def coordinates [Uncountable B] (many : ∀ i, ¬Set.Countable {s | t s = h i}) :
    Coordinates (system r) where
  label := R.label
  label_move := R.label_move
  label_distinct := R.label_distinct
  point_open := point_open h t
  read p i s := (R.data p).2.val (i, s)
  read_mono _ _ hqp i s k he := (R.mono hqp).2 (i, s) k he
  read_move g p i s := by
    rw [system_move, R.move]
    exact g.tableAction_apply (R.data p).2 i s
  decide p i s := by
    obtain ⟨q, hq, k, hk⟩ := decide_entry (R.data p).2 i s
    obtain ⟨z, hz, ez⟩ := R.lift p ((R.data p).1, q) ⟨le_rfl, hq⟩
    exact ⟨z, hz, k, by rw [ez]; exact hk⟩
  realize p i k := by
    obtain ⟨q, hq, s, hs, hk⟩ := realize_entry (R.data p).2 i (many i) k
    obtain ⟨z, hz, ez⟩ := R.lift p ((R.data p).1, q) ⟨le_rfl, hq⟩
    exact ⟨z, hz, s, hs, by rw [ez]; exact hk⟩

end Projection

/-- The concrete product with separate bit and incidence assignments. -/
def productCoordinates (B : Type u) [Uncountable B] [OrderTop D]
    (d : Motion h t →* (D ≃o D)) (many : ∀ i, ¬Set.Countable {s | t s = h i}) :
    Coordinates (system (Motion.productAction B d)) :=
  let R : Projection B (Motion.productAction B d) :=
    ⟨Prod.fst, fun _ _ e => e.1, fun p a ha => ⟨(a, p.2), ⟨ha, le_rfl⟩, rfl⟩,
      fun _ _ => rfl⟩
  R.coordinates many

end
end Halving.Cycles
