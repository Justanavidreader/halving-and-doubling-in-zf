/- Paper reference: Halving-and-doubling.latex, Appendix A.3, Lemma 2(4).
Under CH the schedule supplies countable stages witnessing countability of bounded loop
ideals. -/

import Halving.DiagramsExistence

/-!
# A countable-stage presentation under CH

The CH construction can also keep a certificate of countability for every
proper stage. Its local hypotheses about joins and exits are statements
about individual arrows. The theorem `Stages.countable_loops` then works
with arbitrary bounded directed families on this presentation.
-/

namespace Halving.Diagrams

open Cardinal

namespace Levels.Chart

variable {I T : Type} [LinearOrder I] [LinearOrder T]

theorem Chain.limit_counted [Nonempty T] [Countable T] (L : Chain I T)
    (counted : ∀ t, (L.stage t).Counted) : L.limit.Counted := by
  intro h k
  let f : (Σ t, (L.stage t).C.Hom h k) → L.limit.C.Hom h k :=
    fun x => (emb (L.le_limit x.1)).map x.2
  have _ : ∀ t, Countable ((L.stage t).C.Hom h k) := fun t => counted t h k
  suffices Function.Surjective f from this.countable
  intro x
  obtain ⟨s, y, hy⟩ := L.limit_exhaustive x
  exact ⟨⟨s, y⟩, hy⟩

/-- Even at the final union every initial segment up to one specified
birth is covered by a single countable stage. -/
theorem Chain.limit_stages [Nonempty T] [WellFoundedLT I] (L : Chain I T)
    (reg : ∀ t, (L.stage t).Regular) (counted : ∀ t, (L.stage t).Counted) (h : ℕ) :
    Stages L.limit.birth (fun x : L.limit.C.Arrow h => x.dst = h) := by
  have R := (L.limit_covered reg).regular
  refine ⟨?_, fun _ _ => L.limit.C.loop_prefix,
    fun _ _ _ hx hy => R.joins hx hy, fun _ _ _ hx => R.same_head hx, ?_⟩
  · intro x
    obtain ⟨s, v, hv⟩ := L.limit_exhaustive x.val
    have small : Countable ((L.stage s).C.Arrow h) :=
      (L.stage s).C.arrow_countable h (counted s h)
    let u : (L.stage s).C.Arrow h := ⟨x.dst, v⟩
    have hu : (emb (L.le_limit s)).pos u = x := congrArg (Arrow.mk x.dst) hv
    refine (Set.countable_range ((emb (L.le_limit s)).pos (h := h))).mono ?_
    intro z hz
    have h₁ : L.limit.birth z ≤ L.limit.birth x := hz
    rw [← hu, birth_emb] at h₁
    exact cover_pos _ u z h₁
  · intro x y hx hy
    obtain ⟨g, m, hg, hl, ho, hm, bound⟩ := R.exit hx hy
    exact ⟨g, m, hg, (hl.trans_le (L.limit.C.down m.val)).ne, ho,
      hm.lt_of_ne (fun e => hl.ne (congrArg Arrow.dst e.symm)), bound⟩

variable [WellFoundedLT I]

theorem countable_limit (small : ∀ i : I, (Set.Iic i).Countable) (i : I)
    (g : Set.Iio i → Chart I) (mono : Monotone g)
    (ok : ∀ j, After j.val (g j) ∧ Regular (g j) ∧ Counted (g j)) :
    ∃ b, (Before i b ∧ Regular b ∧ Counted b) ∧ ∀ j, g j ≤ b := by
  by_cases hn : Nonempty (Set.Iio i)
  · have _ : Countable (Set.Iio i) := ((small i).mono Set.Iio_subset_Iic_self).to_subtype
    let L : Chain I (Set.Iio i) := ⟨g, mono⟩
    refine ⟨L.limit, ⟨L.limit_before ?_, (L.limit_covered (fun t => (ok t).2.1)).regular,
      L.limit_counted (fun t => (ok t).2.2)⟩, L.le_limit⟩
    intro t h k x
    exact ((ok t).1.1 x).trans_lt (WithBot.coe_lt_coe.mpr t.property)
  · refine ⟨initial I, ⟨fun _ _ _ => WithBot.bot_lt_coe i, initial_regular, ?_⟩,
      fun j => (hn ⟨j⟩).elim⟩
    exact fun h k => inferInstanceAs (Countable (PLift (k ≤ h)))

theorem exists_countable_stages (S : Schedule I) (small : ∀ i : I, (Set.Iic i).Countable) :
    ∃ D : Chart I, D.Regular ∧ D.Recurrent ∧
      ∀ h, Stages D.birth (fun x : D.C.Arrow h => x.dst = h) := by
  have _ : Nonempty I := ⟨S.codes.symm (fun _ => 0)⟩
  obtain ⟨b, a, mono, ok⟩ := scheduledChain
    (fun i x => Before i x ∧ Regular x ∧ Counted x)
    (fun i x => After i x ∧ Regular x ∧ Counted x)
    (fun i => Hit (S.request i)) (countable_limit small) (by
      intro i x hx
      obtain ⟨y, xy, hy, ry, cnt, hit⟩ := realize_controlled S i (S.request i) x hx.1 hx.2.1
      exact ⟨y, xy, ⟨hy, ry, cnt hx.2.2⟩, hit⟩)
  let L : Chain I I := ⟨a, mono⟩
  have after (i) : After i (a i) := (ok i).2.2.2.1.1
  have reg (i) : Regular (a i) := (ok i).2.2.2.1.2.1
  have count (i) : Counted (a i) := (ok i).2.2.2.1.2.2
  have bound (i) : a i ≤ L.limit := L.le_limit i
  refine ⟨L.limit, (L.limit_covered reg).regular, ?_, L.limit_stages reg count⟩
  intro i c
  obtain ⟨g, hg⟩ := S.request_repeats i c
  refine ⟨g, fun j => ?_⟩
  let t := g j
  have ba := (ok t).2.1
  refine ⟨b t, a t, ba, bound t, ?_, ?_, ?_⟩
  · rw [← (hg j).2.2]
    exact (ok t).2.2.2.2
  · exact (covers_of_after (bound i) (after i)).extend ((ok t).1 i (hg j).1) (ba.trans (bound t))
  · intro r l y fresh
    apply next_age (after t) ba _ y fresh
    intro u hu
    exact (covers_of_after (mono hu.le) (after u)).extend ((ok t).1 u hu) ba

end Levels.Chart

/-- A CH instance carrying the original countable-stage witnesses.
This is a pure theorem of the ambient type theory about the constructed
category and all its bounded directed families of loops. -/
theorem diagram_lemma_countable_stages (ch : Cardinal.continuum.{0} = ℵ₁) :
    ∃ D : Levels.Chart Schedule.Stage, D.C.DiagramLaws Schedule.Stage ∧ D.C.SmallArrows ∧
      #(Σ h, D.C.Arrow h) ≤ ℵ₁ ∧ (∀ {H k}, k < H → #(D.C.Hom H k) = ℵ₁) ∧
      ∀ h, Stages D.birth (fun x : D.C.Arrow h => x.dst = h) := by
  let S := Schedule.underCH ch
  obtain ⟨D, reg, rec, stages⟩ := Levels.Chart.exists_countable_stages S Schedule.small
  refine ⟨D, Levels.Chart.diagram_laws S reg rec, D.smallArrows S ch.le,
    (D.total_bound S).trans_eq ch, ?_, stages⟩
  intro H k hk
  exact le_antisymm ((D.hom_bound S H k).trans_eq ch) (rec.manyArrows S hk)

end Halving.Diagrams
