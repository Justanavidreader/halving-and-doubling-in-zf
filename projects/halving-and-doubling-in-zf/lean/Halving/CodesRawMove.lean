/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7.
Transport of the raw codes at individual conditions follows from relabelling of diagrams
and names. -/

import Halving.CodesRow

/-!
# Transport of condition-indexed raw codes

Only the transport of local admissibility and equality at principal
filters is needed as input. The permutation and the rotation are fixed
independently of the conditions at which those tests are read.
-/

namespace Halving.Codes.Reference

open Halving.Cycles Halving.Support

noncomputable section

universe u d g w

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ} {m : ℕ}
variable {D : Type d} [PartialOrder D] {G : Type g} [Group G]
variable {L : Set I} {R : Layout h t L G D} {J J' : Set D}
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
variable {c : Reference R m} {s : D} {x y : (system r).Name}

private theorem move_point {A A' : LocalNames D (system r).Name} (V' : LocalFacts R r m A')
    (T : A.Transport A') (k : G) (g : Rotation h) (hg : On Lᶜ g)
    (hk : ∀ d, R.act k d ∈ J' ↔ d ∈ J)
    (diag : ∀ d, T.diag d = R.act k d)
    (name : ∀ a, T.name a = (Motion.spin t g * R.perm k) • a)
    (p : R.Place c.ideal J) {σ : ℕ → (system r).Name} {X : A.system.CanonicalFibre J}
    (hx : A.Represents s x X)
    (hσ : ∀ j, A.Represents (c.atIndex p j) (R.perm p.val • σ j) X) :
    ∃ Y : A'.system.CanonicalFibre J',
      A'.Represents (R.act k s) ((Motion.spin t g * R.perm k) • x) Y ∧
      ∀ j, A'.Represents (R.act (k * p.val) (c.chain.seq j))
        (R.perm (k * p.val) •
          (restrict (c.W j) (pull (R.perm (k * p.val)) g) +ᵥ σ j)) Y := by
  have eq : T.diag '' J = J' := by
    ext v
    obtain ⟨d, rfl⟩ := T.diag.surjective v
    have im : T.diag d ∈ T.diag '' J ↔ d ∈ J :=
      ⟨fun ⟨_, ha, he⟩ => T.diag.injective he ▸ ha, Set.mem_image_of_mem _⟩
    rw [im, diag, hk]
  subst J'
  let H : Passage R T := ⟨k, g, hg, diag, name⟩
  refine ⟨T.canonical J X, ?_, ?_⟩
  · rw [← diag, ← name]
    exact (LocalNames.Represents.move_iff T).mpr hx
  · exact fun j => (H.move_rep V' p.val _ _ _).mpr (hσ j)

variable {A A' : SumData h t B → LocalNames D (system r).Name}
variable {b : Cut ↪ B} {d : SumData h t B} {z : Code h m (system r).Name}

/-- A certificate at one scope transports to a certificate at the
corresponding scope in the transported ideal. -/
theorem raw.move (V' : ∀ w, LocalFacts R r m (A' w))
    (k : R.Place J J') (g : Rotation h) (hg : On Lᶜ g)
    (T : ∀ w, (A w).Transport (A' (Motion.sumAction h t B (Motion.spin t g * R.perm k.val) w)))
    (diag : ∀ w v, (T w).diag v = R.act k.val v)
    (name : ∀ w a, (T w).name a = (Motion.spin t g * R.perm k.val) • a)
    (H : c.raw b A J s d x y z) :
    c.raw b A' J' (R.act k.val s) (Motion.sumAction h t B (Motion.spin t g * R.perm k.val) d)
      ((Motion.spin t g * R.perm k.val) • x) ((Motion.spin t g * R.perm k.val) • y) z := by
  obtain ⟨p, σ, τ, cert, reps⟩ := H
  refine ⟨_, _, _, cert.move k g, ?_⟩
  intro u hu
  let M := Motion.sumAction h t B (Motion.spin t g * R.perm k.val)
  obtain ⟨w, rfl⟩ := M.surjective u
  obtain ⟨X, Y, hx, hy, atXY⟩ := reps w (M.le_iff_le.mp hu)
  obtain ⟨X', hx', hσ⟩ := move_point (V' _) (T w) k.val g hg k.property
    (diag w) (name w) p (σ := σ) hx (fun j => (atXY j).1)
  obtain ⟨Y', hy', hτ⟩ := move_point (V' _) (T w) k.val g hg k.property
    (diag w) (name w) p (σ := τ) hy (fun j => (atXY j).2)
  exact ⟨X', Y', hx', hy', fun j => ⟨hσ j, hτ j⟩⟩

end
end Halving.Codes.Reference
