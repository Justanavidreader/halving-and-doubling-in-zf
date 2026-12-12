/- Paper reference: Halving-and-doubling.latex, §7.
Single-condition certificates fix root readings and rotation records for chosen
representatives. -/

import Halving.CodesCondition

/-!
# Certificates on single conditions

A certificate fixes the bit readings and all the simultaneous rotation
records of the chosen sequence of representatives. The cutoff is required
to distinguish diagrams on the countable cone above the first placed
term. We allow every certified cutoff, which avoids a negative test for
minimality. The cutoff itself is part of the code.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section
universe u v d g w

variable {I S B : Type u} {h : I → ℕ} {t : S → ℕ} {m : ℕ}
variable {D : Type d} [PartialOrder D] {G : Type g} [Group G]
variable {L : Set I} {R : Layout h t L G D} {J : Set D}
variable {N : Type v} [AddAction (Rotation h) N]

/-- Only the marker readings at the actual exceptional sites are used. -/
theorem record_congr {W : Set I} {x y : N} {z z' : Vector h m}
    (hz : ∀ i ∈ sites h W x y, z i = z' i) : record W x y z = record W x y z' := by
  have eq := packet_shift (a := x) (b := y) (z := z') (z' := z)
    (g := 0) (E := sites h W x y) (fun _ _ => rfl)
    (by intro i hi; simpa using hz i hi)
  simpa only [record, zero_vadd] using eq

def Layout.truncated (R : Layout h t L G D) (b : Cut ↪ B) (a : Labels I S B)
    (α : Cut) (d : D) (β : Set.Iio α) : Bool × Bool :=
  R.rootBits (along b a) d β.val

namespace Reference

variable (c : Reference R m)

/-- A placed term of the reference chain. -/
def atIndex (p : R.Place c.ideal J) (j : ℕ) := R.act p.val (c.chain.seq j)

theorem atIndex_mem (p : R.Place c.ideal J) (j : ℕ) : c.atIndex p j ∈ J :=
  (p.property _).mpr (c.chain.seq_mem j)

theorem atIndex_mono (p : R.Place c.ideal J) : Monotone (c.atIndex p) :=
  (R.act _).monotone.comp c.chain.mono

theorem atIndex_cofinal (p : R.Place c.ideal J) (d : D) (hd : d ∈ J) :
    ∃ j, d ≤ c.atIndex p j := by
  obtain ⟨s, rfl⟩ := (R.act p.val).surjective d
  obtain ⟨j, hj⟩ := c.chain.cofinal _ ((p.property _).mp hd)
  exact ⟨j, (R.act _).monotone hj⟩

def above (p : R.Place c.ideal J) := {d | d ∈ J ∧ c.atIndex p 0 ≤ d}

theorem above_countable (p : R.Place c.ideal J) : (c.above p).Countable := by
  refine (c.chain.count.image (R.act p.val)).mono ?_
  rintro d ⟨hd, hle⟩
  obtain ⟨x, rfl⟩ := (R.act p.val).surjective d
  exact ⟨x, ⟨(p.property _).mp hd, (R.act _).le_iff_le.mp hle⟩, rfl⟩

theorem in_above (p : R.Place c.ideal J) (j : ℕ) : c.atIndex p j ∈ c.above p :=
  ⟨c.atIndex_mem _ _, c.atIndex_mono _ (Nat.zero_le _)⟩

/-- The labels to inspect form a countable set, even if each entire
diagram uses uncountably many labels. -/
def readSet (p : R.Place c.ideal J) : Set (I ⊕ S) :=
  (fun d => Sum.inl (R.root d).1) '' c.above p ∪
    (fun d => Sum.inr (R.root d).2) '' c.above p

theorem readSet_countable (p : R.Place c.ideal J) : (c.readSet p).Countable :=
  ((c.above_countable p).image _).union ((c.above_countable p).image _)

theorem separator {p : R.Place c.ideal J} {b : Cut ↪ B} {a : Labels I S B}
    (ha : Set.InjOn (along b a) (c.readSet p)) :
    ∃ α : Cut, Set.InjOn (R.truncated b a α) (c.above p) := by
  let := (c.above_countable p).to_subtype
  have inj : Function.Injective (fun d : c.above p => R.rootBits (along b a) d.val) := by
    intro d e he
    apply Subtype.ext
    apply R.recover _ d.property.2 e.property.2
    apply Prod.ext
    · exact Sum.inl.inj (ha (Or.inl ⟨_, d.property, rfl⟩) (Or.inl ⟨_, e.property, rfl⟩)
        (funext fun i => congrArg Prod.fst (congrFun he i)))
    · exact Sum.inr.inj (ha (Or.inr ⟨_, d.property, rfl⟩) (Or.inr ⟨_, e.property, rfl⟩)
        (funext fun i => congrArg Prod.snd (congrFun he i)))
  obtain ⟨α, hα⟩ := exists_truncation _ inj
  exact ⟨α, fun d hd e he eq => congrArg Subtype.val
    (hα (a₁ := ⟨d, hd⟩) (a₂ := ⟨e, he⟩) eq)⟩

/-- Coordinate in the actual table read by a reference site. -/
def cell (p : R.Place c.ideal J) (j : ℕ) (i : I) : I × S :=
  ((R.perm p.val).permI i, (R.perm p.val).permS (R.root (c.chain.seq j)).2)

theorem column_congr (p : R.Place c.ideal J) (j : ℕ) (i : I) {f f' : Table h t}
    (he : f' (c.cell p j i).1 (c.cell p j i).2 = f (c.cell p j i).1 (c.cell p j i).2) :
    c.column f' p.val j i = c.column f p.val j i := by
  unfold column moveTable
  exact congrArg _ (congrArg (· + _) (congrArg _ he))

/-- A certificate at a partial assignment. The lists of names are in the
reference coordinates, before placement. No filter or dense set occurs here. -/
def Records (b : Cut ↪ B) (d : SumData h t B) (p : R.Place c.ideal J)
    (x y : ℕ → N) (z : Code h m N) : Prop :=
  ∀ a f, Fills d a f →
    Set.InjOn (R.truncated b a z.1.1) (c.above p) ∧
    (∀ j, z.1.2 j = R.truncated b a z.1.1 (c.atIndex p j)) ∧
    ∀ j, (z.2 j).val = record (c.W j) (x j) (y j) (c.column f p.val j)

variable {c} {b : Cut ↪ B} {d e w : SumData h t B} {p k : R.Place c.ideal J}
variable {x y x' y' : ℕ → N} {z : Code h m N}

theorem Records.mono (H : c.Records b d p x y z) (hwd : w ≤ d) :
    c.Records b w p x y z := fun a f hf => H a f (hf.weaker hwd)

/-- Every condition has a strengthening deciding a full record of the two
countable lists. The exceptional sets need only be countable term by term. -/
theorem records_dense (b : Cut ↪ B) (d : SumData h t B) (p : R.Place c.ideal J)
    (x y : ℕ → N)
    (hx : ∀ j, (exceptional h (c.W j) (x j)).Countable)
    (hy : ∀ j, (exceptional h (c.W j) (y j)).Countable) :
    ∃ e ≤ d, ∃ z, c.Records b e p x y z := by
  obtain ⟨a, f, hf, inj⟩ := Fills.distinct d b (c.readSet_countable p)
  obtain ⟨α, hα⟩ := c.separator inj
  let := countable_cut α
  let U := c.readSet p ×ˢ Set.range (fun β : Set.Iio α => b β.val)
  let V := ⋃ j, c.cell p j '' sites h (c.W j) (x j) (y j)
  have hu : U.Countable := (c.readSet_countable p).prod (Set.countable_range _)
  have hv : V.Countable := Set.countable_iUnion fun j => ((hx j).union (hy j)).image _
  obtain ⟨e, he, stable⟩ := hf.lock_both hu hv
  let z : Code h m N :=
    (⟨α, fun j => R.truncated b a α (c.atIndex p j)⟩,
      fun j => ⟨_, record_countable (c.column f p.val j) (hx j) (hy j)⟩)
  refine ⟨e, he, z, ?_⟩
  intro a' f' hf'
  obtain ⟨bits, table⟩ := stable _ _ hf'
  have read (s : D) (hs : s ∈ c.above p) :
      R.truncated b a' α s = R.truncated b a α s := by
    funext β
    exact Prod.ext (bits _ _ ⟨Or.inl ⟨_, hs, rfl⟩, β, rfl⟩)
      (bits _ _ ⟨Or.inr ⟨_, hs, rfl⟩, β, rfl⟩)
  refine ⟨?_, fun j => (read _ (c.in_above p j)).symm, ?_⟩
  · intro s hs r hr eq
    exact hα hs hr ((read s hs).symm.trans (eq.trans (read r hr)))
  · intro j
    apply record_congr
    intro i hi
    exact (c.column_congr p j i (table _ _ (Set.mem_iUnion.mpr ⟨j, i, hi, rfl⟩))).symm

/-- Under any common strengthening a common code forces a common diagram
at all sufficiently late stages. -/
theorem Records.tail (H : c.Records b d p x y z) (H' : c.Records b e k x' y' z)
    (hwd : w ≤ d) (hwe : w ≤ e) : TailEq (c.atIndex p) (c.atIndex k) := by
  obtain ⟨a, f, hf⟩ := Fills.exists_fill w
  obtain ⟨inj, left, _⟩ := H _ _ (hf.weaker hwd)
  obtain ⟨_, right, _⟩ := H' _ _ (hf.weaker hwe)
  obtain ⟨j, hj⟩ := c.atIndex_cofinal k _ (c.atIndex_mem p 0)
  refine ⟨j, ?_⟩
  intro l hl
  exact inj (c.in_above p l) ⟨c.atIndex_mem k l, hj.trans (c.atIndex_mono k hl)⟩
    ((left l).symm.trans (right l))

/-- At the common terms, the same finite rotation carries both names.
The witness is a `2^m`-multiple on the permitted sites of that term. -/
theorem Records.diagonal (H : c.Records b d p x y z) (H' : c.Records b e k x' y' z)
    (hwd : w ≤ d) (hwe : w ≤ e) :
    ∃ n, ∀ j ≥ n, c.atIndex p j = c.atIndex k j ∧
      ∃ g : Rotation h, On (c.W j) g ∧
        ((2 ^ m : ℕ) • g) +ᵥ x j = x' j ∧ ((2 ^ m : ℕ) • g) +ᵥ y j = y' j := by
  obtain ⟨n, hn⟩ := H.tail H' hwd hwe
  obtain ⟨a, f, hf⟩ := Fills.exists_fill w
  refine ⟨n, fun j hj => ⟨hn j hj, ?_⟩⟩
  exact common_record (((H a f (hf.weaker hwd)).2.2 j).symm.trans
    ((H' a f (hf.weaker hwe)).2.2 j)) (c.same_column f (hn j hj))

end Reference
end
end Halving.Codes
