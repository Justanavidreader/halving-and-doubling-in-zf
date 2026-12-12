/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Repeated insertions preserve prescribed paths through later charts. -/

import Halving.DiagramsScheduleRun

/-!
# Repeated insertions with prescribed paths

The local first-letter block of a copy may be transported through any
chart extension because every arrow of the same or an earlier age is
already present in the chart where the copy was created.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I] {A B D : Chart I} {H k : ℕ}

theorem lift_inserted (bd : B ≤ D) {a b m : B.C.Arrow H} {n : ℕ → B.C.Arrow H}
    (P : Inserted B.birth a b m n) :
    Inserted D.birth ((emb bd).pos a) ((emb bd).pos b) ((emb bd).pos m)
      (fun i => (emb bd).pos (n i)) where
  above := lt_of_le_not_ge ((emb bd).pos_le.mpr P.above.le)
    (fun he => P.above.not_ge ((emb bd).pos_le.mp he))
  old_a := by rw [birth_emb, birth_emb]; exact P.old_a
  old_b := by rw [birth_emb, birth_emb]; exact P.old_b
  attached := (emb bd).pos_le.mpr P.attached
  terms i := ⟨(emb bd).pos_le.mpr (P.terms i).1, (emb bd).pos_le.mpr (P.terms i).2⟩
  divisors := by
    intro t ht htm
    rw [birth_emb] at ht
    obtain ⟨u, rfl⟩ := cover_pos bd m t ht.le
    rw [birth_emb] at ht
    obtain ⟨i, hi⟩ := P.divisors ht ((emb bd).pos_le.mp htm)
    exact ⟨i, (emb bd).pos_le.mpr hi⟩
  block := by
    obtain ⟨L, hm, block, prop⟩ := P.block
    refine ⟨(emb bd).pos '' L, ⟨m, hm, rfl⟩, ?_, ?_⟩
    · intro x y hxy hx hy
      rw [birth_emb] at hx hy
      obtain ⟨u, rfl⟩ := cover_pos bd m x hx.le
      obtain ⟨v, rfl⟩ := cover_pos bd m y hy.le
      rw [birth_emb] at hx hy
      have bi := block ((emb bd).pos_le.mp hxy) hx hy
      constructor
      · rintro ⟨u', hu', eq⟩
        have e := (emb bd).pos_injective eq
        exact ⟨v, bi.mp (e ▸ hu'), rfl⟩
      · rintro ⟨v', hv', eq⟩
        have e := (emb bd).pos_injective eq
        exact ⟨u, bi.mpr (e ▸ hv'), rfl⟩
    · rintro x t ⟨u, hu, rfl⟩ ht hxt
      rw [birth_emb] at ht
      obtain ⟨v, rfl⟩ := cover_pos bd m t ht.le
      rw [birth_emb] at ht
      exact (emb bd).pos_le.mpr (prop hu ht ((emb bd).pos_le.mp hxt))

/-- The desired local condition on a loop in the completed chart. -/
def Realizes (D : Chart I) (a : D.C.Hom H (k+1)) (e : D.C.Hom (k+1) k)
    (P : Path a) (m : D.C.Hom H H) : Prop :=
  D.C.mul m (D.C.mul a e) = D.C.mul a e ∧
    Inserted D.birth (Arrow.mk (k+1) a) (Arrow.mk k (D.C.mul a e)) (Arrow.mk H m)
      (fun n => Arrow.mk H (P.n n))

/-- Pull a path back when its individual coefficients are present. The
right factors are supplied by conservativity, not by the stage bound. -/
theorem pull_path (ad : A ≤ D) (a : A.C.Hom H (k+1)) (P : Path ((emb ad).map a))
    (avail : ∀ n, ∃ x, (emb ad).map x = P.n n) :
    ∃ Q : Path a, ∀ n, (emb ad).map (Q.n n) = P.n n := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp avail
  refine ⟨⟨f, ?_, ?_, ?_⟩, hf⟩
  · exact (emb ad).inj (((hf 0).trans P.start).trans ((emb ad).one H).symm)
  · intro i j hij
    obtain ⟨d, hd⟩ := P.inc hij
    rw [← hf, ← hf] at hd
    obtain ⟨x, _, hx⟩ := (emb ad).factor _ _ _ hd
    exact ⟨x, hx⟩
  · intro i
    obtain ⟨c, hc⟩ := P.bound i
    rw [← hf] at hc
    obtain ⟨x, _, hx⟩ := (emb ad).factor _ _ _ hc
    exact ⟨x, hx⟩

/-- Use one scheduled execution on the original parameters. -/
theorem Hit.copy (ab : A ≤ B) (bd : B ≤ D)
    (a : D.C.Hom H (k+1)) (e : D.C.Hom (k+1) k) (P : Path a)
    (hit : Hit ⟨true, H, k, D.slot a, D.slot e, fun n => D.slot (P.n n), default, default⟩ A B)
    (ha : ∃ x, (emb (ab.trans bd)).map x = a)
    (he : ∃ x, (emb (ab.trans bd)).map x = e)
    (hn : ∀ n, ∃ x, (emb (ab.trans bd)).map x = P.n n) :
    ∃ m : B.C.Hom H H, (¬ ∃ x, (emb ab).map x = m) ∧
      Realizes D a e P ((emb bd).map m) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨e', rfl⟩ := he
  obtain ⟨Q, pull⟩ := pull_path (ab.trans bd) a' P hn
  obtain ⟨_, fire, _⟩ := hit
  obtain ⟨m, fresh, fixes, spec⟩ := fire rfl a' e' Q
    ⟨(slot_emb _ _).symm, (slot_emb _ _).symm,
      fun n => (slot_emb (ab.trans bd) _).symm.trans (congrArg D.slot (pull n))⟩
  have b_eq : D.C.mul ((emb (ab.trans bd)).map a') ((emb (ab.trans bd)).map e') =
      (emb bd).map ((emb ab).map (A.C.mul a' e')) :=
    ((emb (ab.trans bd)).mul _ _).symm.trans (map_trans ab bd _).symm
  refine ⟨m, fresh, ?_, ?_⟩
  · rw [b_eq]
    exact ((emb bd).mul _ _).symm.trans (congrArg (emb bd).map fixes)
  · rw [b_eq]
    have nodes : (fun n => Arrow.mk H (P.n n) : ℕ → D.C.Arrow H) =
        (fun n => Arrow.mk H ((emb bd).map ((emb ab).map (Q.n n)))) := by
      funext n
      rw [map_trans, pull]
    rw [nodes]
    have eq : Arrow.mk (k+1) ((emb (ab.trans bd)).map a') =
        (Arrow.mk (k+1) ((emb bd).map ((emb ab).map a')) : D.C.Arrow H) :=
      congrArg (Arrow.mk (k+1)) (map_trans ab bd _).symm
    rw [eq]
    exact lift_inserted bd spec

theorem Recurrent.insertions (R : Recurrent D) (S : Schedule I)
    (a : D.C.Hom H (k+1)) (e : D.C.Hom (k+1) k) (P : Path a) :
    ∃ m : I → D.C.Hom H H, Function.Injective (D.age ∘ m) ∧ ∀ j, Realizes D a e P (m j) := by
  let c : Command I := ⟨true, H, k, D.slot a, D.slot e, fun n => D.slot (P.n n), default, default⟩
  obtain ⟨i, hi⟩ := S.boundAge (fun n => max (max (D.age a) (D.age e)) (D.age (P.n n)))
  obtain ⟨ha, he⟩ := max_le_iff.mp (max_le_iff.mp (hi 0)).1
  obtain ⟨g, runs⟩ := R i c
  have oneRun (j : I) : ∃ m : D.C.Hom H H, D.age m = (g j : WithBot I) ∧
      Realizes D a e P m := by
    obtain ⟨A, B, ab, bd, hit, cov, age⟩ := runs j
    obtain ⟨m, fresh, spec⟩ := Hit.copy ab bd a e P hit (cov a ha) (cov e he)
      (fun n => cov _ (max_le_iff.mp (hi n)).2)
    exact ⟨_, (age_emb bd m).trans (age _ fresh), spec⟩
  obtain ⟨m, hm⟩ := Classical.skolem.mp oneRun
  refine ⟨m, fun i j h => ?_, fun j => (hm j).2⟩
  exact g.injective (WithBot.coe_injective (((hm i).1.symm.trans h).trans (hm j).1))

end Halving.Diagrams.Levels.Chart
