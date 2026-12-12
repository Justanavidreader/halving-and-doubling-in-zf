/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7.
Common pair codes agree up to one rotation at each common strengthening. -/

import Halving.CodesSealMove

/-!
# Condition-indexed codes for scoped names

For each condition `p`, the single position presentation `A p` may be
obtained from its principal filter. The record of a pair is certified
at one condition and has to keep representing that pair at every
strengthening. This asks for no simultaneous generic filter. At any
common extension of two certificates with the same code a single
rotation on the common sites works at every further strengthening.
-/

namespace Halving.Codes.Reference

open Halving.Cycles Halving.Support

noncomputable section

universe u d g w

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ} {m : ℕ}
variable {D : Type d} [PartialOrder D] {G : Type g} [Group G]
variable {L : Set I} {R : Layout h t L G D} {J J' : Set D}
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}

variable (c : Reference R m) (b : Cut ↪ B)
variable (A : SumData h t B → LocalNames D (system r).Name)

/-- A raw code for two names considered at the same position in an ideal.
There is just one pair of lists of representatives and one placement. -/
def raw (J : Set D) (s : D) (d : SumData h t B) (x y : (system r).Name) (z : Code h m (system r).Name) : Prop :=
  ∃ (p : R.Place c.ideal J) (σ τ : ℕ → (system r).Name), c.Records b d p σ τ z ∧
    ∀ w ≤ d, ∃ X Y : (A w).system.CanonicalFibre J,
      (A w).Represents s x X ∧ (A w).Represents s y Y ∧
      ∀ j, (A w).Represents (c.atIndex p j) (R.perm p.val • σ j) X ∧
        (A w).Represents (c.atIndex p j) (R.perm p.val • τ j) Y

/-- One representative per diagram, valid on every further refinement. -/
def Uniform (J : Set D) (s : D) (d : SumData h t B) (x : (system r).Name) : Prop :=
  ∃ f : J → (system r).Name, ∀ w ≤ d, ∃ X : (A w).system.CanonicalFibre J,
    (A w).Represents s x X ∧ ∀ j : J, (A w).Represents j.val (f j) X

variable {c b A} {s : D} {d e w : SumData h t B}
variable {x y x' y' : (system r).Name} {z : Code h m (system r).Name}

theorem raw.mono (H : c.raw b A J s d x y z) (hwd : w ≤ d) : c.raw b A J s w x y z := by
  obtain ⟨p, σ, τ, cert, reps⟩ := H
  exact ⟨p, σ, τ, cert.mono hwd, fun v hv => reps v (hv.trans hwd)⟩

theorem raw_dense (b : Cut ↪ B) (p : R.Place c.ideal J)
    (hx : Uniform A J s d x) (hy : Uniform A J s d y) :
    ∃ e ≤ d, ∃ z, c.raw b A J s e x y z := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨l, hl⟩ := hy
  let pos (j : ℕ) : J := ⟨c.atIndex p j, c.atIndex_mem _ _⟩
  let σ (j : ℕ) := (R.perm p.val)⁻¹ • f (pos j)
  let τ (j : ℕ) := (R.perm p.val)⁻¹ • l (pos j)
  obtain ⟨e, he, z, cert⟩ := records_dense b d p σ τ
    (fun _ => name_exceptional_countable r _ _) (fun _ => name_exceptional_countable r _ _)
  refine ⟨e, he, z, p, σ, τ, cert, ?_⟩
  intro v hv
  obtain ⟨X, hX, hX'⟩ := hf v (hv.trans he)
  obtain ⟨Y, hY, hY'⟩ := hl v (hv.trans he)
  refine ⟨X, Y, hX, hY, ?_⟩
  intro j
  unfold σ τ
  rw [smul_inv_smul, smul_inv_smul]
  exact ⟨hX' (pos j), hY' (pos j)⟩

/-- The simultaneous element of the common rotation group supplied by
an overlap is independent of any subsequent choice of refinement. -/
theorem raw.overlap (V : ∀ w, LocalFacts R r m (A w)) (low : R.low m s)
    (H : c.raw b A J s d x y z) (H' : c.raw b A J s e x' y' z)
    (hwd : w ≤ d) (hwe : w ≤ e) :
    ∃ k : rotationGroup h (R.core J) m, ∀ v ≤ w,
      (A v).eq s (k.val +ᵥ x) x' ∧ (A v).eq s (k.val +ᵥ y) y' := by
  obtain ⟨p, σ, τ, cert, reps⟩ := H
  obtain ⟨p', σ', τ', cert', reps'⟩ := H'
  obtain ⟨j, hj⟩ := cert.diagonal cert' hwd hwe
  obtain ⟨hd, g, hg, hσ, hτ⟩ := hj j le_rfl
  have mem := c.spin_mem p.val j g hg
  let k : rotationGroup h (R.core J) m := ⟨_, restrict_mem_rotationGroup mem⟩
  refine ⟨k, ?_⟩
  intro v hv
  obtain ⟨X, Y, hX, hY, atXY⟩ := reps v (hv.trans hwd)
  obtain ⟨X', Y', hX', hY', atXY'⟩ := reps' v (hv.trans hwe)
  let := (V v).action (c.base p)
  have act {a a' : (system r).Name} {U U' : (A v).system.CanonicalFibre J}
      (ha : (A v).Represents (c.atIndex p j) (R.perm p.val • a) U)
      (ha' : (A v).Represents (c.atIndex p' j) (R.perm p'.val • a') U')
      (eq : ((2 ^ m : ℕ) • g) +ᵥ a = a') : k +ᵥ U = U' := by
    have ha'' := (c.same_rep (V v) hd a' U').mpr ha'
    rw [← eq, push_name] at ha''
    exact ((V v).descend (c.base p) mem (c.low_placed p.val j) ha).unique ha''
  have left := act (atXY j).1 (atXY' j).1 hσ
  have right := act (atXY j).2 (atXY' j).2 hτ
  have mx : (A v).Represents s (k.val +ᵥ x) (k +ᵥ X) :=
    (V v).invisible.rotated_rep (c.base p) low k.val (R.sub (c.base p) k.property) hX
  have my : (A v).Represents s (k.val +ᵥ y) (k +ᵥ Y) :=
    (V v).invisible.rotated_rep (c.base p) low k.val (R.sub (c.base p) k.property) hY
  exact ⟨mx.eq (left.symm ▸ hX'), my.eq (right.symm ▸ hY')⟩

theorem raw.unique (V : ∀ w, LocalFacts R r m (A w)) (low : R.low m s)
    (H : c.raw b A J s d x y z) (H' : c.raw b A J s d x' y' z) :
    ∃ k : rotationGroup h (R.core J) m,
      (A d).eq s (k.val +ᵥ x) x' ∧ (A d).eq s (k.val +ᵥ y) y' := by
  obtain ⟨k, hk⟩ := H.overlap V low H' le_rfl le_rfl
  exact ⟨k, hk d le_rfl⟩

end
end Halving.Codes.Reference
