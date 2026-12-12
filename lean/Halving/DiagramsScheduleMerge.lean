/- Paper reference: Halving-and-doubling.latex, §2 and Appendix A.
Exact finite overlaps survive from execution to the final diagram. -/

import Halving.DiagramsScheduleRun
import Halving.DiagramsMerge

/-!
# Lifting exact overlaps to the final diagram

Mark one generating pair in each nonempty overlap of a finite plan.
When the marks are all present, their meaning pulls back to the earlier
chart. At a successful step there are no new arrows below the new links.
Conservative extension then detects every equality of later continuations
at a pair already tested at the execution stage.
-/

namespace Halving.Diagrams.Levels.Chart

variable {I : Type} [LinearOrder I] {A B D : Chart I} {c : Command I}

/-- Arrows occurring in any of the marks. -/
def HasMarks (c : Command I) (ad : A ≤ D) : Prop :=
  ∀ i j r (u : D.C.Hom (row c i) r) (v : D.C.Hom (row c j) r),
    c.marks i.val j.val = some (r, D.slot u, D.slot v) →
      ∃ u' v', (emb ad).map u' = u ∧ (emb ad).map v' = v

theorem marks_bound (S : Schedule I) (c : Command I) :
    ∃ t : I, ∀ (A D : Chart I) (ad : A ≤ D), Covers t ad → HasMarks c ad := by
  let f : ℕ → ℕ → WithBot I := fun m n =>
    match c.marks m n with
    | none => ⊥
    | some (_, a, b) => max (a.1 : WithBot I) (b.1 : WithBot I)
  obtain ⟨g, hg⟩ := Classical.skolem.mp (fun m => S.boundAge (f m))
  obtain ⟨t, ht⟩ := S.bound g
  refine ⟨t, fun A D ad cov i j r u v he => ?_⟩
  have h : f i.val j.val ≤ (t : WithBot I) :=
    (hg _ _).trans (WithBot.coe_le_coe.mpr (ht _).le)
  simp only [f, he] at h
  obtain ⟨hu, hv⟩ := max_le_iff.mp h
  obtain ⟨u', eu⟩ := cov u hu
  obtain ⟨v', ev⟩ := cov v hv
  exact ⟨u', v', eu, ev⟩

/-- A finite plan really can be coded by the table in a command. -/
theorem mark_plan (D : Chart I) (n H : ℕ) (q : ℕ → ℕ)
    (P : D.C.Plan (fun i : Fin n => q i.val)) :
    ∃ marks, ReadMerge ⟨false, H, n, default, default, default, q, marks⟩ D P := by
  have pair (i j : Fin n) : ∃ m : Option (ℕ × Slot I × Slot I),
      ∀ l (x : D.C.Hom (q i.val) l) (y : D.C.Hom (q j.val) l),
        (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩ ↔
          ∃ r, ∃ u : D.C.Hom (q i.val) r, ∃ v : D.C.Hom (q j.val) r,
            m = some (r, D.slot u, D.slot v) ∧
            ∃ z, D.C.mul u z = x ∧ D.C.mul v z = y := by
    by_cases e : ∃ l, ∃ x : D.C.Hom (q i.val) l, ∃ y : D.C.Hom (q j.val) l,
        (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩
    · obtain ⟨l, x, y, he⟩ := e
      obtain ⟨r, u, v, Huv⟩ := P.overlap x y he
      refine ⟨some (r, D.slot u, D.slot v), fun _ a b => ?_⟩
      rw [Huv]
      constructor
      · exact fun h => ⟨r, u, v, rfl, h⟩
      · rintro ⟨r', u', v', eq, h⟩
        obtain ⟨rfl, eq'⟩ := Prod.mk.inj (Option.some.inj eq)
        obtain ⟨hu, hv⟩ := Prod.mk.inj eq'
        rw [D.inj hu, D.inj hv]
        exact h
    · refine ⟨none, fun l x y => ?_⟩
      exact ⟨fun h => (e ⟨l, x, y, h⟩).elim, fun ⟨_, _, _, h, _⟩ => nomatch h⟩
  choose m hm using pair
  let marks := fun i j : ℕ =>
    if hi : i < n then if hj : j < n then m ⟨i, hi⟩ ⟨j, hj⟩ else none else none
  refine ⟨marks, fun i j l x y => ?_⟩
  simpa only [marks, row, dite_eq_left i.isLt, dite_eq_left j.isLt] using hm i j l x y

theorem ReadMerge.pull {P : D.C.Plan (row c)} (R : ReadMerge c D P)
    (ad : A ≤ D) (marks : HasMarks c ad) :
    ∃ Q : A.C.Plan (row c), ReadMerge c A Q ∧
      ∀ i j l (x : A.C.Hom (row c i) l) (y : A.C.Hom (row c j) l),
        (Q.eqv l).r ⟨i, x⟩ ⟨j, y⟩ ↔ (P.eqv l).r ⟨i, (emb ad).map x⟩ ⟨j, (emb ad).map y⟩ := by
  let E (l : ℕ) : Setoid (A.C.Tagged (row c) l) :=
    Setoid.comap (fun x => ⟨x.1, (emb ad).map x.2⟩) (P.eqv l)
  have read (i j : Fin c.k) (l : ℕ) (x : A.C.Hom (row c i) l) (y : A.C.Hom (row c j) l) :
      (E l).r ⟨i, x⟩ ⟨j, y⟩ ↔
        ∃ r, ∃ u : A.C.Hom (row c i) r, ∃ v : A.C.Hom (row c j) r,
          c.marks i.val j.val = some (r, A.slot u, A.slot v) ∧
          ∃ z, A.C.mul u z = x ∧ A.C.mul v z = y := by
    refine (R i j l ((emb ad).map x) ((emb ad).map y)).trans ?_
    constructor
    · rintro ⟨r, u, v, he, z, hx, hy⟩
      obtain ⟨u', v', rfl, rfl⟩ := marks i j r u v he
      obtain ⟨z', rfl, hz⟩ := (emb ad).factor _ _ _ hx
      rw [slot_emb, slot_emb] at he
      exact ⟨r, u', v', he, z', hz, (emb ad).inj (((emb ad).mul _ _).trans hy)⟩
    · rintro ⟨r, u, v, he, z, rfl, rfl⟩
      exact ⟨r, (emb ad).map u, (emb ad).map v, by rw [slot_emb, slot_emb, he],
        (emb ad).map z, ((emb ad).mul _ _).symm, ((emb ad).mul _ _).symm⟩
  have plan : ∀ ⦃i j : Fin c.k⦄ ⦃l⦄ (x : A.C.Hom (row c i) l) (y : A.C.Hom (row c j) l),
      (E l).r ⟨i, x⟩ ⟨j, y⟩ → ∃ r, ∃ u : A.C.Hom (row c i) r, ∃ v : A.C.Hom (row c j) r,
        ∀ ⦃t⦄ (a : A.C.Hom (row c i) t) (b : A.C.Hom (row c j) t),
          (E t).r ⟨i, a⟩ ⟨j, b⟩ ↔ ∃ z, A.C.mul u z = a ∧ A.C.mul v z = b := by
    intro i j l x y h
    obtain ⟨r, u, v, he, _⟩ := (read i j l x y).mp h
    refine ⟨r, u, v, fun t a b => (read i j t a b).trans ?_⟩
    constructor
    · rintro ⟨r', u', v', eq, hz⟩
      obtain ⟨rfl, eq'⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans eq))
      obtain ⟨hu, hv⟩ := Prod.mk.inj eq'
      rw [A.inj hu, A.inj hv]
      exact hz
    · exact fun h => ⟨r, u, v, he, h⟩
  exact ⟨⟨E, plan⟩, read, fun _ _ _ _ _ => Iff.rfl⟩

/-- A common continuation of two links in the final chart first enters
an overlap in the chart where the links are created. -/
theorem Hit.links {P : D.C.Plan (row c)}
    (hit : Hit c A B) (ins : c.insert = false)
    (ab : A ≤ B) (bd : B ≤ D) (marks : HasMarks c (ab.trans bd))
    (R : ReadMerge c D P) (high : ∀ i, row c i < c.h) :
    ∃ link : ∀ i, B.C.Hom c.h (row c i),
      (∀ i, ¬ ∃ x, (emb ab).map x = link i) ∧
      ∀ i j l (x : D.C.Hom (row c i) l) (y : D.C.Hom (row c j) l),
        D.C.mul ((emb bd).map (link i)) x = D.C.mul ((emb bd).map (link j)) y ↔
          (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩ := by
  obtain ⟨Q, read, rel⟩ := R.pull (ab.trans bd) marks
  obtain ⟨_, _, merge⟩ := hit
  obtain ⟨link, fresh, closed, exactness⟩ := merge ins Q high read
  refine ⟨link, fresh, fun i j l x y => ?_⟩
  constructor
  · intro he
    let w : D.C.Arrow c.h := ⟨l, D.C.mul ((emb bd).map (link i)) x⟩
    obtain ⟨z, ⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩ :=
      (emb bd).overlap (Arrow.mk _ (link i)) (Arrow.mk _ (link j)) w
        ⟨x, rfl⟩ ⟨y, he.symm⟩
    change D.C.Hom z.dst l at t
    change B.C.mul (link i) u = z.val at hu
    change B.C.mul (link j) v = z.val at hv
    change D.C.mul ((emb bd).map z.val) t = D.C.mul ((emb bd).map (link i)) x at ht
    obtain ⟨u', rfl⟩ := closed i _ u
    obtain ⟨v', rfl⟩ := closed j _ v
    have pair := (rel _ _ _ _ _).mp ((exactness _ _ _ _ _).mp (hu.trans hv.symm))
    have extended := P.spot_eq.mp (P.rel_mul _ _ pair t)
    have xeq : D.C.mul ((emb (ab.trans bd)).map u') t = x := by
      apply D.C.cancel ((emb bd).map (link i))
      rw [← D.C.assoc, ← map_trans ab bd, ← (emb bd).mul, hu]
      exact ht
    have yeq : D.C.mul ((emb (ab.trans bd)).map v') t = y := by
      apply D.C.cancel ((emb bd).map (link j))
      rw [← D.C.assoc, ← map_trans ab bd, ← (emb bd).mul, hv]
      exact ht.trans he
    rw [← xeq, ← yeq]
    exact extended
  · intro h
    obtain ⟨r, u, v, mark, z, rfl, rfl⟩ := (R i j l x y).mp h
    obtain ⟨u', v', rfl, rfl⟩ := marks i j r u v mark
    have h0 := (R i j r _ _).mpr ⟨r, _, _, mark, D.C.one r, D.C.mul_one _, D.C.mul_one _⟩
    have h1 := (exactness _ _ _ _ _).mpr ((rel _ _ _ _ _).mpr h0)
    rw [← D.C.assoc, ← D.C.assoc, ← map_trans ab bd, ← map_trans ab bd,
      ← (emb bd).mul, ← (emb bd).mul, h1]

/-- Every finite plan has a full family of realizations distinguished by
the age of any single link. -/
theorem Recurrent.mergers (R : Recurrent D) (S : Schedule I)
    {n : ℕ} (q : Fin n → ℕ) (P : D.C.Plan q) (H : ℕ) (high : ∀ i, q i < H) :
    ∃ link : I → ∀ i, D.C.Hom H (q i),
      (∀ i, Function.Injective fun j => D.age (link j i)) ∧
      ∀ t i j l (x : D.C.Hom (q i) l) (y : D.C.Hom (q j) l),
        D.C.mul (link t i) x = D.C.mul (link t j) y ↔
          (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩ := by
  obtain ⟨f, rfl⟩ : ∃ f : ℕ → ℕ, (fun i : Fin n => f i.val) = q := by
    refine ⟨fun i => if h : i < n then q ⟨i,h⟩ else 0, funext fun i => ?_⟩
    exact dite_eq_left i.isLt
  obtain ⟨marks, read⟩ := mark_plan D n H f P
  let c : Command I := ⟨false, H, n, default, default, default, f, marks⟩
  obtain ⟨i, bound⟩ := marks_bound S c
  obtain ⟨g, hg⟩ := R i c
  have oneRun (t : I) : ∃ link : ∀ i : Fin n, D.C.Hom H (f i.val),
      (∀ i, D.age (link i) = (g t : WithBot I)) ∧
      ∀ i j l (x : D.C.Hom (f i.val) l) (y : D.C.Hom (f j.val) l),
        D.C.mul (link i) x = D.C.mul (link j) y ↔ (P.eqv l).r ⟨i, x⟩ ⟨j, y⟩ := by
    obtain ⟨A, B, ab, bd, hit, cov, age⟩ := hg t
    obtain ⟨p, fresh, spec⟩ := hit.links rfl ab bd (bound A D _ cov) read high
    exact ⟨fun i => (emb bd).map (p i), fun i => (age_emb bd _).trans (age _ (fresh i)), spec⟩
  obtain ⟨link, proof⟩ := Classical.skolem.mp oneRun
  refine ⟨link, fun i t u eq => ?_, fun t => (proof t).2⟩
  exact g.injective (WithBot.coe_injective
    (((proof t).1 i).symm.trans (eq.trans ((proof u).1 i))))

theorem Recurrent.hasFinMergers (R : Recurrent D) (S : Schedule I) : D.C.HasFinMergers := by
  intro n q P H high
  obtain ⟨link, _, exactness⟩ := R.mergers S q P H high
  exact ⟨_, exactness (S.codes.symm default)⟩

open scoped Cardinal in
theorem Recurrent.continuum_manyArrows (R : Recurrent D) (S : Schedule I) :
    ∀ {H k}, k < H → 𝔠 ≤ #(D.C.Hom H k) := by
  intro H k hk
  let q := fun _ : Fin 1 => k
  let P : D.C.Plan q := {
    eqv := fun _ => ⊥
    overlap := by
      intro i j l x y eq
      have ij : i = j := Subsingleton.elim _ _
      subst j
      refine ⟨k, D.C.one k, D.C.one k, ?_⟩
      intro t a b
      change (Sigma.mk i a : D.C.Tagged q t) = Sigma.mk i b ↔ _
      constructor
      · intro e
        have h : a = b := eq_of_heq (Sigma.mk.inj e).2
        exact ⟨a, D.C.one_mul a, (D.C.one_mul a).trans h⟩
      · rintro ⟨z, rfl, rfl⟩
        rfl
  }
  obtain ⟨link, inj, _⟩ := R.mergers S q P H (fun _ => hk)
  have h : Function.Injective (fun i => link i 0) :=
    fun _ _ eq => inj 0 (congrArg D.age eq)
  exact S.card.symm.le.trans (Cardinal.mk_le_of_injective h)

theorem Recurrent.manyArrows (R : Recurrent D) (S : Schedule I) : D.C.ManyArrows :=
  fun hk => Cardinal.aleph_one_le_continuum.trans (R.continuum_manyArrows S hk)

end Halving.Diagrams.Levels.Chart
