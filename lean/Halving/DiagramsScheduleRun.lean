/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Requests present at an earlier stage can be executed repeatedly. -/

import Halving.DiagramsScheduleHits

/-!
# Repeated executions in the final chart

If all the parameters of a command in the final chart are present by a
given stage, we can pull them back to the input chart of each selected
execution. Each fresh output then has exactly the age of that execution.
-/

namespace Halving.Diagrams

namespace Schedule

variable {I : Type} [LinearOrder I] (S : Schedule I)

include S in
/-- Include the initial arrows, stamped at the bottom element. -/
theorem boundAge (f : ℕ → WithBot I) : ∃ i : I, ∀ n, f n ≤ i := by
  let d := S.codes.symm (fun _ => 0)
  obtain ⟨i, hi⟩ := S.bound (fun n => WithBot.unbotD d (f n))
  refine ⟨i, fun n => ?_⟩
  have e : WithBot.unbotD d (f n) < i := hi n
  cases hf : f n using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe j =>
    apply WithBot.coe_le_coe.mpr
    rw [hf] at e
    exact le_of_lt e

end Schedule

namespace Levels.Chart

variable {I : Type} [LinearOrder I] {A B D : Chart I}

/-- All arrows stamped at most i in D come from A. -/
def Covers (i : I) (h : A ≤ D) : Prop :=
  ∀ ⦃r t⦄ (x : D.C.Hom r t), D.age x ≤ i → ∃ y, (emb h).map y = x

/-- Each command can be executed on a full-sized set of stages beyond
any specified age. -/
def Recurrent (D : Chart I) : Prop :=
  ∀ (i : I) (c : Command I), ∃ g : I ↪ I, ∀ j, ∃ A B : Chart I,
    ∃ (hab : A ≤ B) (hbd : B ≤ D), Hit c A B ∧ Covers i (hab.trans hbd) ∧
      ∀ ⦃r t⦄ (y : B.C.Hom r t), (¬ ∃ x, (emb hab).map x = y) → B.age y = g j

theorem covers_of_after {i : I} (h : A ≤ D) (F : After i A) : Covers i h := by
  obtain ⟨r, t, x, he⟩ := F.2
  exact fun _ _ y hy => cover h x y (hy.trans_eq he.symm)

theorem Covers.extend {i : I} {had : A ≤ D} (p : Covers i had)
    (hab : A ≤ B) (hbd : B ≤ D) : Covers i hbd := by
  intro r t y hy
  obtain ⟨x, hx⟩ := p y hy
  exact ⟨_, (map_trans hab hbd x).trans hx⟩

theorem next_age {i : I} (F : After i B) (hab : A ≤ B)
    (old : ∀ j < i, Covers j hab) {r t} (y : B.C.Hom r t)
    (fresh : ¬ ∃ x, (emb hab).map x = y) : B.age y = i := by
  apply (F.1 y).eq_or_lt.resolve_right
  intro hy
  apply fresh
  cases e : B.age y using WithBot.recBotCoe with
  | bot => exact cover hab (A.C.one 0) y (e.trans_le bot_le)
  | coe j =>
    rw [e] at hy
    exact old j (WithBot.coe_lt_coe.mp hy) y e.le

variable [WellFoundedLT I]

/-- Use a direct limit at each cut and a genuine chart operation at each
successor. The final direct limit contains every requested execution. -/
theorem recurrent_of_steps (S : Schedule I)
    (limB : ∀ (i : I) (g : Set.Iio i → Chart I), Monotone g →
      (∀ j, After j.val (g j) ∧ Regular (g j)) →
      ∃ b, (Before i b ∧ Regular b) ∧ ∀ j, g j ≤ b)
    (supB : ∀ g : I → Chart I, Monotone g → (∀ i, Regular (g i)) →
      ∃ s, Regular s ∧ ∀ i, g i ≤ s)
    (step : ∀ (i : I) (c : Command I) (a : Chart I), Before i a → Regular a →
      ∃ b, a ≤ b ∧ After i b ∧ Regular b ∧ Hit c a b) :
    ∃ D : Chart I, Regular D ∧ Recurrent D := by
  obtain ⟨b, a, mono, ok⟩ := scheduledChain
    (fun i x => Before i x ∧ Regular x) (fun i x => After i x ∧ Regular x)
    (fun i => Hit (S.request i)) limB (by
      intro i x hx
      obtain ⟨y, xy, hy, ry, hit⟩ := step i (S.request i) x hx.1 hx.2
      exact ⟨y, xy, ⟨hy, ry⟩, hit⟩)
  have after (i) : After i (a i) := (ok i).2.2.2.1.1
  obtain ⟨D, rd, bound⟩ := supB a mono (fun i => (ok i).2.2.2.1.2)
  refine ⟨D, rd, fun i c => ?_⟩
  obtain ⟨g, hg⟩ := S.request_repeats i c
  refine ⟨g, fun j => ?_⟩
  let t := g j
  have ba := (ok t).2.1
  have bd := ba.trans (bound t)
  refine ⟨b t, a t, ba, bound t, ?_, ?_, ?_⟩
  · rw [← (hg j).2.2]
    exact (ok t).2.2.2.2
  · exact (covers_of_after (bound i) (after i)).extend ((ok t).1 i (hg j).1) bd
  · intro r l y fresh
    apply next_age (after t) ba _ y fresh
    intro u hu
    exact (covers_of_after (mono hu.le) (after u)).extend ((ok t).1 u hu) ba

end Levels.Chart
end Halving.Diagrams
