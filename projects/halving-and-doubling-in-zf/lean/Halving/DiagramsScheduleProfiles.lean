/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
A recurrent chart copies a countable bounded loop ideal. -/

import Halving.DiagramsScheduleInsert

/-!
# Copying an entire bounded ideal in a recurrent chart

Stage size is unrestricted. We use countability only when enumerating the
given ideal. The argument about a later divisor of the anchor works at
any birth stage and does not require a bound on all arrows at that stage.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I] {D : Chart I} {H k : ℕ}

namespace Regular

variable (R : Regular D) {a b m : D.C.Arrow H} {n : ℕ → D.C.Arrow H}

include R

theorem gate_le {x g t w : D.C.Arrow H} (hg : Gate D.birth x g)
    (ht : D.birth t < D.birth x) (hn : ¬ t ≤ x) (hx : x ≤ w) (hw : t ≤ w) : g ≤ w := by
  obtain ⟨z, j, hz⟩ := R.joins hx hw
  rw [max_eq_left ht.le] at hz
  have hold : D.birth z < D.birth x := hz.lt_of_ne
    fun e => hn (R.same_head j.left e ht j.right)
  exact (hg.least hold j.left).trans (j.least hx hw)

theorem first_join (P : Inserted D.birth a b m n) {z : D.C.Arrow H}
    (hz : z ≤ a) (he : D.birth z = D.birth m) : Joins z m b := by
  refine ⟨hz.trans P.above.le, P.attached, ?_⟩
  intro w hzw hmw
  obtain ⟨y, j, hy⟩ := R.joins hzw hmw
  rw [he, max_self] at hy
  rcases hy.eq_or_lt with e | lt
  · obtain ⟨_, hm, block, exit⟩ := P.block
    have h := (block j.left he e).mpr ((block j.right rfl e).mp hm)
    exact (P.above.not_ge (exit h P.old_a hz)).elim
  · exact (P.gate.least lt j.right).trans (j.least hzw hmw)

/-- Descend to the first stage where the two arrows can be compared. -/
theorem profile [WellFoundedLT I] (P : Inserted D.birth a b m n)
    {z : D.C.Arrow H} (hz : z ≤ a) : (∃ i, z ≤ n i) ∨ Joins z m b := by
  induction hi : D.birth z using WellFoundedLT.induction generalizing z with
  | ind i ih =>
    rcases lt_trichotomy (D.birth z) (D.birth m) with old | same | new
    · by_cases hm : z ≤ m
      · exact Or.inl (P.divisors old hm)
      exact Or.inr ⟨hz.trans P.above.le, P.attached,
        fun _ hzw hmw => R.gate_le P.gate old hm hmw hzw⟩
    · exact Or.inr (R.first_join P hz same)
    · have ha := P.old_a.trans new
      obtain ⟨g, _, hg, _⟩ := R.exit hz ha
      rcases ih (D.birth g) (hi ▸ hg.old) (hg.least ha hz) rfl with ⟨j, hj⟩ | j
      · exact Or.inl ⟨j, hg.extends_word.trans hj⟩
      · exact Or.inr ⟨hz.trans P.above.le, P.attached, fun _ hzw hmw =>
          j.least (R.gate_le hg new (fun h => P.outside (h.trans hz)) hzw hmw) hmw⟩

theorem exact_prefixes [WellFoundedLT I] (P : Inserted D.birth a b m n)
    {z : D.C.Arrow H} : (z ≤ m ∧ z ≤ a) ↔ ∃ i, z ≤ n i := by
  constructor
  · rintro ⟨hm, ha⟩
    rcases R.profile P ha with h | j
    · exact h
    · exact (P.old_b.ne (congrArg D.birth (le_antisymm (j.least hm le_rfl) P.attached))).elim
  · rintro ⟨i, hi⟩
    exact ⟨hi.trans (P.terms i).2, hi.trans (P.terms i).1⟩

theorem other_join (P : Inserted D.birth a b m n) {m' : D.C.Arrow H}
    {n' : ℕ → D.C.Arrow H} (Q : Inserted D.birth a b m' n')
    (age : D.birth m < D.birth m') : Joins m m' b := by
  have hn : ¬m ≤ m' := by
    intro h
    obtain ⟨i, hi⟩ := Q.divisors age h
    exact P.outside (hi.trans (Q.terms i).1)
  exact ⟨P.attached, Q.attached, fun _ h h' => R.gate_le Q.gate age hn h' h⟩

/-- Enumerate the ideal and take successive upper bounds in it. -/
theorem cofinal_sequence {U : Set (D.C.Arrow H)} {e : D.C.Arrow H}
    (he : e ∈ U) (directed : DirectedOn (· ≤ ·) U)
    (bounded : ∀ x ∈ U, x ≤ a) (loops : ∀ x ∈ U, x.dst = H) :
    ∃ n : ℕ → D.C.Arrow H, n 0 = e ∧ Monotone n ∧ (∀ i, n i ∈ U) ∧
      ∀ x ∈ U, ∃ i, x ≤ n i := by
  have compat : Loops U := by
    intro x hx y hy
    obtain ⟨w, hw, h₁, h₂⟩ := directed _ hx _ hy
    exact ⟨w, h₁, h₂, loops _ hw⟩
  obtain ⟨f, hf⟩ := (R.thin a U bounded compat).exists_eq_range ⟨e, he⟩
  have member (i : ℕ) : f i ∈ U := by rw [hf]; exact ⟨i, rfl⟩
  have next (i : ℕ) (x : U) : ∃ z : U, x.val ≤ z.val ∧ f i ≤ z.val := by
    obtain ⟨z, hz, hxz, hfz⟩ := directed x.val x.property (f i) (member i)
    exact ⟨⟨z, hz⟩, hxz, hfz⟩
  let p : ℕ → U := Nat.rec ⟨e, he⟩ (fun i x => (next i x).choose)
  refine ⟨fun i => (p i).val, rfl, monotone_nat_of_le_succ ?_, fun i => (p i).property, ?_⟩
  · exact fun i => (next i (p i)).choose_spec.1
  · intro x hx
    rw [hf] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i+1, (next i (p i)).choose_spec.2⟩

/-- Type the cofinal sequence as a path through the loop hom-set. -/
theorem cofinal_path (a : D.C.Hom H (k+1)) {U : Set (D.C.Arrow H)}
    (he : Arrow.mk H (D.C.one H) ∈ U) (directed : DirectedOn (· ≤ ·) U)
    (bounded : ∀ x ∈ U, x ≤ Arrow.mk (k+1) a) (loops : ∀ x ∈ U, x.dst = H) :
    ∃ P : Path a, (∀ i, Arrow.mk H (P.n i) ∈ U) ∧ ∀ x ∈ U, ∃ i, x ≤ Arrow.mk H (P.n i) := by
  obtain ⟨n, start, inc, mem, cofinal⟩ := R.cofinal_sequence he directed bounded loops
  have typed (i : ℕ) : ∃ y : D.C.Hom H H, Arrow.mk H y = n i := by
    have eq := loops _ (mem i)
    cases e : n i with
    | mk l x =>
      rw [e] at eq
      change l = H at eq
      subst l
      exact ⟨x, rfl⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp typed
  refine ⟨⟨f, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact eq_of_heq (Arrow.mk.inj ((hf 0).trans start)).2
  · intro i j hij
    exact le_iff.mp ((hf i).trans_le ((inc hij).trans_eq (hf j).symm))
  · intro i
    exact le_iff.mp ((hf i).trans_le (bounded _ (mem i)))
  · exact fun i => (hf i).symm ▸ mem i
  · intro x hx
    obtain ⟨i, hi⟩ := cofinal x hx
    exact ⟨i, hi.trans_eq (hf i).symm⟩

end Regular

/-- A copy family indexed by the scheduling order, with the exact profile
and all pairwise joins. -/
theorem Recurrent.copies [WellFoundedLT I] (R : Recurrent D) (S : Schedule I) (reg : Regular D)
    (a : D.C.Hom H (k+1)) (e : D.C.Hom (k+1) k) (U : Set (D.C.Arrow H))
    (nonempty : U.Nonempty) (directed : DirectedOn (· ≤ ·) U) (lower : IsLowerSet U)
    (bounded : ∀ x ∈ U, x ≤ Arrow.mk (k+1) a) (loops : ∀ x ∈ U, x.dst = H) :
    ∃ m : I → D.C.Hom H H,
      (∀ i, D.C.mul (m i) (D.C.mul a e) = D.C.mul a e) ∧
      (∀ i, {x | x ≤ (Arrow.mk H (m i) : D.C.Arrow H)} ∩
        {x | x ≤ Arrow.mk (k+1) a} = U) ∧
      (∀ i x, x ≤ Arrow.mk (k+1) a → x ∉ U →
        Joins x (Arrow.mk H (m i)) (Arrow.mk k (D.C.mul a e))) ∧
      ∀ i j, i ≠ j → Joins (Arrow.mk H (m i)) (Arrow.mk H (m j))
        (Arrow.mk k (D.C.mul a e)) := by
  obtain ⟨x, hx⟩ := nonempty
  have he : Arrow.mk H (D.C.one H) ∈ U := lower ⟨x.val, D.C.one_mul x.val⟩ hx
  obtain ⟨P, mem, cofinal⟩ := reg.cofinal_path a he directed bounded loops
  obtain ⟨m, inj, data⟩ := R.insertions S a e P
  refine ⟨m, fun i => (data i).1, ?_, ?_, ?_⟩
  · intro i
    apply Set.ext
    intro x
    exact (reg.exact_prefixes (data i).2).trans
      ⟨fun ⟨j, hj⟩ => lower hj (mem j), cofinal x⟩
  · intro i z hz hnz
    rcases reg.profile (data i).2 hz with ⟨j, hj⟩ | hj
    · exact (hnz (lower hj (mem j))).elim
    · exact hj
  · intro i j hij
    have ne : D.age (m i) ≠ D.age (m j) := inj.ne hij
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact reg.other_join (data i).2 (data j).2 lt
    · exact (reg.other_join (data j).2 (data i).2 gt).symm

end Halving.Diagrams.Levels.Chart
