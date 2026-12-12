/- Paper reference: Halving-and-doubling.latex, §8.
Checked natural numbers and countable ordinals supply the ordinal parameters of CH. -/

import Halving.CHLanguage

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient.AtomicData

namespace Halving

noncomputable section

universe v w

variable {P : Type w} [PartialOrder P] [OrderTop P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{0} P Γ)

open SymmetricSystem (Name)

private abbrev vonNeumannNat (n : ℕ) : ZFSet.{0} := ZFSet.mk (PSet.ofNat n)

private theorem omega_cases {a : ZFSet.{0}} (ha : a ∈ ZFSet.omega) :
    ∃ n, a = vonNeumannNat n := by
  induction a using Quotient.ind with
  | _ a =>
    obtain ⟨⟨n⟩, h⟩ := ha
    exact ⟨n, ZFSet.sound h⟩

private theorem vonNeumannNat_mem (n : ℕ) : vonNeumannNat n ∈ ZFSet.omega :=
  ⟨⟨n⟩, PSet.Equiv.rfl⟩

private theorem vonNeumannNat_eq (n : ℕ) : vonNeumannNat n = (n : Ordinal.{0}).toZFSet := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Ordinal.toZFSet_zero]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one, ← ih]
    rfl

private theorem forces_checkedEmpty {n} (v : Fin n → S.Name) (p : P) (i : Fin n) :
    S.Forces v p (SetLanguage.empty i) ↔ S.atomic.EqF p (v i) (Name.check ∅) := by
  simp only [SymmetricSystem.Forces, SetLanguage.empty,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_neg S.atomic_regular, forceFormula_mem]
  constructor
  · intro h
    apply S.eq_of_same_members
    intro a q hqp
    exact ⟨fun ha => (h a q hqp ha).elim, fun ha => (S.not_mem_empty q a (by simpa using ha)).elim⟩
  · intro h a q hqp ha
    have he := S.atomic.eq_mono hqp h
    have hm := (S.atomic.mem_congr (S.atomic.eq_refl q a) he).mp ha
    exact S.not_mem_empty q a (by simpa using hm)

omit [OrderTop P] in
private theorem forces_successor_rename {n} (v : Fin n → S.Name) (p : P) (b a : Fin n) :
    S.atomic.ForceFormula v p (SetLanguage.successor b a) ↔
      S.atomic.ForceFormula ![v b, v a] p (SetLanguage.successor 0 1) := by
  simp only [SetLanguage.successor,
    S.atomic.forceFormula_rename S.atomic_regular]
  have e : v ∘ ![b, a] = ![v b, v a] ∘ ![0, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

private theorem forces_checkedSuccessor (p : P) (a b : S.Name) (x : ZFSet.{0})
    (he : S.atomic.EqF p a (Name.check x)) :
    S.Forces ![b, a] p (SetLanguage.successor 0 1) ↔
      S.atomic.EqF p b (Name.check (insert x x)) := by
  have heq (i : Fin 2) : S.atomic.EqF p (![b, a] i) (![b, Name.check x] i) := by
    fin_cases i
    · exact S.atomic.eq_refl p b
    · exact he
  refine (S.atomic.forceFormula_tuple_congr (SetLanguage.successor 0 1) _ _ p heq).trans ?_
  simp only [SetLanguage.successor, Formula.iff,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, forceFormula_conj, forceFormula_disj,
    forceFormula_mem, forceFormula_equal]
  constructor
  · intro h
    apply S.eq_of_same_members
    intro y q hqp
    exact ((S.check_successor x y q).trans
      ⟨(h y).2 q hqp, (h y).1 q hqp⟩).symm
  · intro h y
    have hm (q : P) (hqp : q ≤ p) :=
      S.atomic.mem_congr (S.atomic.eq_refl q y) (S.atomic.eq_mono hqp h)
    exact ⟨fun q hqp hq => (S.check_successor x y q).mp ((hm q hqp).mp hq),
      fun q hqp hq => (hm q hqp).mpr ((S.check_successor x y q).mpr hq)⟩

private theorem forces_inductiveSet_iff {n} (v : Fin n → S.Name) (p : P) (i : Fin n) :
    S.Forces v p (inductiveSet i) ↔
      S.atomic.MemF p (Name.check ∅) (v i) ∧
      ∀ a : S.Name, ∀ q, q ≤ p → S.atomic.MemF q a (v i) →
        ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ b : S.Name, S.atomic.MemF s b (v i) ∧
          S.Forces ![b, a] s (SetLanguage.successor 0 1) := by
  change S.atomic.ForceFormula v p (inductiveSet i) ↔ _
  rw [inductiveSet, S.atomic.forceFormula_rename S.atomic_regular, forceFormula_conj]
  change
    (S.atomic.ForceFormula (v ∘ ![i]) p (.ex (.conj (.mem 1 0) (SetLanguage.empty 1))) ∧
      S.atomic.ForceFormula (v ∘ ![i]) p
        (.all (.imp (.mem 1 0) (.ex (.conj (.mem 2 0) (SetLanguage.successor 2 1)))))) ↔ _
  apply and_congr
  · simp only [forceFormula_ex, forceFormula_conj, forceFormula_mem]
    change (∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a : S.Name,
      S.atomic.MemF r a (v i) ∧
        S.Forces (Fin.snoc (v ∘ ![i]) a) r (SetLanguage.empty 1)) ↔ _
    simp only [forces_checkedEmpty]
    constructor
    · intro h
      apply S.atomic_regular.2
      intro q hqp
      obtain ⟨r, hrq, a, ha, he⟩ := h q hqp
      exact ⟨r, hrq, (S.atomic.mem_congr he (S.atomic.eq_refl r (v i))).mp ha⟩
    · intro h q hqp
      exact ⟨q, le_rfl, Name.check ∅, S.atomic.mem_mono hqp h, S.atomic.eq_refl q _⟩
  · simp only [S.atomic.forceFormula_all S.atomic_regular, S.atomic.forceFormula_imp S.atomic_regular,
      forceFormula_ex, forceFormula_conj, forceFormula_mem]
    constructor
    · intro h a q hqp ha r hrq
      obtain ⟨s, hsr, b, hb, hs⟩ := h a q hqp ha r hrq
      exact ⟨s, hsr, b, hb, (forces_successor_rename S _ _ _ _).mp hs⟩
    · intro h a q hqp ha r hrq
      obtain ⟨s, hsr, b, hb, hs⟩ := h a q hqp ha r hrq
      exact ⟨s, hsr, b, hb, (forces_successor_rename S _ _ _ _).mpr hs⟩

/-- Checked ω is the least inductive set, with the comparison taken over every HS name. -/
theorem forces_omegaObject (p : P) :
    S.Forces ![Name.check ZFSet.omega] p omegaObject := by
  refine ⟨(forces_inductiveSet_iff S _ _ _).mpr ?_, ?_⟩
  · refine ⟨S.check_mem_of_mem ZFSet.omega_zero p, ?_⟩
    intro a q _ ha r hrq
    obtain ⟨s, hsr, x, hx, he⟩ := (S.mem_check ZFSet.omega a q).mp ha r hrq
    refine ⟨s, hsr, Name.check (insert x x), S.check_mem_of_mem (ZFSet.omega_succ hx) s, ?_⟩
    exact (forces_checkedSuccessor S s a _ x he).mpr (S.atomic.eq_refl s _)
  · change S.atomic.ForceFormula ![Name.check ZFSet.omega] p
      (.all (.imp (inductiveSet 1) (SetLanguage.subset 0 1)))
    rw [S.atomic.forceFormula_all S.atomic_regular]
    intro X
    rw [S.atomic.forceFormula_imp S.atomic_regular]
    intro q _ hX
    change S.Forces (Fin.snoc ![Name.check ZFSet.omega] X) q (SetLanguage.subset 0 1)
    rw [S.forces_subset]
    obtain ⟨hzero, hsucc⟩ := (forces_inductiveSet_iff S _ _ _).mp hX
    have hnat (n : ℕ) : S.atomic.MemF q (Name.check (vonNeumannNat n)) X := by
      induction n with
      | zero => exact hzero
      | succ n ih =>
        apply S.atomic_regular.2
        intro r hrq
        obtain ⟨s, hsr, b, hb, hb'⟩ := hsucc _ q le_rfl ih r hrq
        have he := (forces_checkedSuccessor S s _ _ _ (S.atomic.eq_refl s _)).mp hb'
        exact ⟨s, hsr, (S.atomic.mem_congr he (S.atomic.eq_refl s X)).mp hb⟩
    intro a r hrq ha
    apply S.atomic_regular.2
    intro t htr
    obtain ⟨s, hst, x, hx, he⟩ := (S.mem_check ZFSet.omega a r).mp ha t htr
    obtain ⟨n, rfl⟩ := omega_cases hx
    exact ⟨s, hst, (S.atomic.mem_congr he (S.atomic.eq_refl s X)).mpr
      (S.atomic.mem_mono (hst.trans (htr.trans hrq)) (hnat n))⟩

omit [OrderTop P] in
private theorem forces_transitiveSet_iff {n} (v : Fin n → S.Name) (p : P) (i : Fin n) :
    S.Forces v p (SetLanguage.transitiveSet i) ↔
      ∀ x y : S.Name, ∀ q, q ≤ p → S.atomic.MemF q x (v i) →
        ∀ r, r ≤ q → S.atomic.MemF r y x → S.atomic.MemF r y (v i) := by
  simp only [SymmetricSystem.Forces, SetLanguage.transitiveSet,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, forceFormula_mem]
  rfl

private theorem forces_checkOrdinal_transitive {n} (v : Fin n → S.Name) (p : P) (i : Fin n)
    (α : Ordinal.{0}) (he : S.atomic.EqF p (v i) (Name.check α.toZFSet)) :
    S.Forces v p (SetLanguage.transitiveSet i) := by
  apply (forces_transitiveSet_iff S v p i).mpr
  intro x y q hqp hx r hrq hy
  have hx' := (S.atomic.mem_congr (S.atomic.eq_refl q x) (S.atomic.eq_mono hqp he)).mp hx
  have he' := S.atomic.eq_mono (hrq.trans hqp) he
  apply (S.atomic.mem_congr (S.atomic.eq_refl r y) he').mpr
  apply (S.mem_check α.toZFSet y r).mpr
  intro t htr
  obtain ⟨s, hst, a, ha, hxa⟩ := (S.mem_check α.toZFSet x q).mp hx' t (htr.trans hrq)
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have hy' := (S.atomic.mem_congr (S.atomic.eq_refl s y) hxa).mp
    (S.atomic.mem_mono (hst.trans htr) hy)
  obtain ⟨u, hus, b, hb, hyb⟩ := (S.mem_check β.toZFSet y s).mp hy' s le_rfl
  exact ⟨u, hus.trans hst, b, Ordinal.toZFSet_monotone hβ.le hb, hyb⟩

private theorem check_upair (x y : ZFSet.{0}) :
    Name.check (S := S) ({x, y} : ZFSet.{0}) = (Name.check x).pair (Name.check y) := by
  apply Name.ext
  apply ZFSet.ext
  intro z
  change z ∈ checkName (S.code ⊤) {x, y} ↔
    z ∈ pairName (S.code ⊤) (checkName (S.code ⊤) x) (checkName (S.code ⊤) y)
  simp [mem_checkName_iff, pairName, or_and_right, exists_or, eq_comm]

private theorem check_opair (x y : ZFSet.{0}) :
    Name.check (S := S) (ZFSet.pair x y) = (Name.check x).opair (Name.check y) := by
  rw [ZFSet.pair, check_upair, check_upair, ← ZFSet.pair_eq_singleton, check_upair]
  rfl

private def groundGraph {D R : ZFSet.{0}} (f : D ↪ R) : ZFSet.{0} :=
  ZFSet.range fun a : D => ZFSet.pair a.val (f a).val

private theorem check_graph_members {D R : ZFSet.{0}} (f : D ↪ R)
    (b : S.Name) (p : P) (h : S.atomic.MemF p b (Name.check (groundGraph f))) :
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a : D,
      S.atomic.EqF r b ((Name.check a.val).opair (Name.check (f a).val)) := by
  intro q hqp
  obtain ⟨r, hrq, z, hz, he⟩ := (S.mem_check (groundGraph f) b p).mp h q hqp
  obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hz
  exact ⟨r, hrq, a, by simpa only [check_opair] using he⟩

private theorem check_graph_entry {D R : ZFSet.{0}} (f : D ↪ R) (a : D) (p : P) :
    S.App p (Name.check (groundGraph f)) (Name.check a.val) (Name.check (f a).val) := by
  rw [S.app_iff_mem_opair, ← check_opair]
  apply S.check_mem_of_mem _ p
  change ZFSet.pair a.val (f a).val ∈ ZFSet.range _
  exact ZFSet.mem_range.mpr ⟨a, rfl⟩

private theorem check_graph_app {D R : ZFSet.{0}} (f : D ↪ R)
    {x y : S.Name} {p : P} (h : S.App p (Name.check (groundGraph f)) x y) :
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a : D,
      S.atomic.EqF r x (Name.check a.val) ∧ S.atomic.EqF r y (Name.check (f a).val) := by
  intro q hqp
  obtain ⟨r, hrq, a, he⟩ :=
    check_graph_members S f _ p ((S.app_iff_mem_opair p _ _ _).mp h) q hqp
  exact ⟨r, hrq, a, S.eq_opair_iff.mp he⟩

private theorem forces_ground_injection {D R : ZFSet.{0}} (f : D ↪ R) (p : P) :
    S.Forces ![Name.check (groundGraph f), Name.check D, Name.check R] p
      (SetLanguage.injection 0 1 2) := by
  simp only [SymmetricSystem.Forces, SetLanguage.injection, SetLanguage.mapsTo, SetLanguage.functionOn,
    S.atomic.forceFormula_rename S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, forceFormula_conj, forceFormula_ex,
    forceFormula_mem, forceFormula_equal, S.forces_edge, S.forces_orderedPair]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro b q _ hb t htq
    obtain ⟨r, hrt, a, he⟩ := check_graph_members S f b q hb t htq
    refine ⟨r, hrt, Name.check a.val, ?_⟩
    exact fun s hsr => ⟨s, le_rfl, Name.check (f a).val,
      S.check_mem_of_mem a.property s, S.atomic.eq_mono hsr he⟩
  · intro x q _ hx t htq
    obtain ⟨r, hrt, a, ha, he⟩ := (S.mem_check D x q).mp hx t htq
    let i : D := ⟨a, ha⟩
    have app := check_graph_entry S f i r
    refine ⟨r, hrt, Name.check (f i).val,
      (S.app_congr (S.atomic.eq_refl r _) he (S.atomic.eq_refl r _)).mpr app, ?_⟩
    intro y s hsr hy
    apply S.atomic_regular.1
    intro u hus
    obtain ⟨v, hvu, j, hxj, hyj⟩ := check_graph_app S f hy u hus
    have hi : i = j := Subtype.ext ((S.eq_check_iff i.val j.val v).mp
      (S.atomic.eq_trans (S.atomic.eq_symm (S.atomic.eq_mono (hvu.trans (hus.trans hsr)) he)) hxj))
    exact ⟨v, hvu, hi ▸ hyj⟩
  · intro x y q _ _ r _ hxy
    apply S.atomic_regular.2
    intro t htr
    obtain ⟨s, hst, i, _, hy⟩ := check_graph_app S f hxy t htr
    exact ⟨s, hst, (S.atomic.mem_congr hy (S.atomic.eq_refl s _)).mpr
      (S.check_mem_of_mem (f i).property s)⟩
  · intro x y z q _ _ r _ _ s _ ⟨hx, hy⟩
    apply S.atomic_regular.1
    intro t hts
    obtain ⟨u, hut, i, hxi, hzi⟩ := check_graph_app S f hx t hts
    obtain ⟨v, hvu, j, hyj, hzj⟩ := check_graph_app S f hy u (hut.trans hts)
    have hval := (S.eq_check_iff (f i).val (f j).val v).mp
      (S.atomic.eq_trans (S.atomic.eq_symm (S.atomic.eq_mono hvu hzi)) hzj)
    obtain rfl := f.injective (Subtype.ext hval)
    exact ⟨v, hvu.trans hut, S.atomic.eq_trans (S.atomic.eq_mono hvu hxi) (S.atomic.eq_symm hyj)⟩

private theorem countable_ordinal_injects {a : ZFSet.{0}} (ha : a ∈ omegaOne) :
    Nonempty (a ↪ ZFSet.omega.{0}) := by
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  let represent (x : Set.Iio β) : β.toZFSet :=
    ⟨x.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr x.property⟩
  have hsurj : Function.Surjective represent := by
    intro x
    obtain ⟨γ, hγ, he⟩ := Ordinal.mem_toZFSet_iff.mp x.property
    exact ⟨⟨γ, hγ⟩, Subtype.ext he⟩
  have : Countable (Set.Iio β) := Cardinal.countable_Iio_of_lt_omega_one hβ
  have hc : Countable β.toZFSet := hsurj.countable
  obtain ⟨e⟩ := countable_iff_nonempty_embedding.mp hc
  let natEmbedding : ℕ ↪ ZFSet.omega.{0} :=
    ⟨fun n => ⟨vonNeumannNat n, vonNeumannNat_mem n⟩, fun m n h => by
      have he : vonNeumannNat m = vonNeumannNat n := congrArg Subtype.val h
      rw [vonNeumannNat_eq, vonNeumannNat_eq] at he
      exact Nat.cast_injective (Ordinal.toZFSet_injective he)⟩
  exact ⟨e.trans natEmbedding⟩

omit [OrderTop P] in
private theorem forces_injection_rename {n} (v : Fin n → S.Name) (p : P) (f d r : Fin n) :
    S.Forces v p (SetLanguage.injection f d r) ↔
      S.Forces ![v f, v d, v r] p (SetLanguage.injection 0 1 2) := by
  simp only [SymmetricSystem.Forces, SetLanguage.injection,
    S.atomic.forceFormula_rename S.atomic_regular]
  have e : v ∘ ![f, d, r] = ![v f, v d, v r] ∘ ![0, 1, 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

/-- The checked first uncountable ordinal is transitive with transitive
members, and each member admits an internal injection into checked ω. -/
theorem forces_smallOrdinal (p : P) :
    S.Forces ![Name.check ZFSet.omega, Name.check omegaOne] p smallOrdinal := by
  refine ⟨forces_checkOrdinal_transitive S _ _ 1 _ (S.atomic.eq_refl _ _), ?_, ?_⟩
  · change S.atomic.ForceFormula ![Name.check ZFSet.omega, Name.check omegaOne] p
      (.all (.imp (.mem 2 1) (SetLanguage.transitiveSet 2)))
    rw [S.atomic.forceFormula_all S.atomic_regular]
    intro a
    rw [S.atomic.forceFormula_imp S.atomic_regular]
    intro q _ ha
    apply S.atomic.forceFormula_of_dense S.atomic_regular
    intro r hrq
    obtain ⟨s, hsr, x, hx, he⟩ := (S.mem_check omegaOne a q).mp ha r hrq
    obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨s, hsr, forces_checkOrdinal_transitive S _ s 2 β he⟩
  · change S.atomic.ForceFormula ![Name.check ZFSet.omega, Name.check omegaOne] p
      (.all (.imp (.mem 2 1) (.ex (SetLanguage.injection 3 2 0))))
    rw [S.atomic.forceFormula_all S.atomic_regular]
    intro a
    rw [S.atomic.forceFormula_imp S.atomic_regular]
    intro q _ ha
    rw [forceFormula_ex]
    intro r hrq
    obtain ⟨s, hsr, x, hx, he⟩ := (S.mem_check omegaOne a q).mp ha r hrq
    obtain ⟨f⟩ := countable_ordinal_injects hx
    refine ⟨s, hsr, Name.check (groundGraph f), ?_⟩
    change S.Forces (Fin.snoc (Fin.snoc ![Name.check ZFSet.omega, Name.check omegaOne] a)
      (Name.check (groundGraph f))) s (SetLanguage.injection 3 2 0)
    rw [forces_injection_rename S]
    have hv (i : Fin 3) :
        S.atomic.EqF s (![Name.check (groundGraph f), a, Name.check ZFSet.omega] i)
          (![Name.check (groundGraph f), Name.check x, Name.check ZFSet.omega] i) := by
      fin_cases i
      · exact S.atomic.eq_refl s _
      · exact he
      · exact S.atomic.eq_refl s _
    exact (S.atomic.forceFormula_tuple_congr _ _ _ s hv).mpr (forces_ground_injection S f s)

end
end Halving
