/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7.
Equal codes determine a single diagonal orbit on the corresponding fibre. -/

import Halving.CodesLocal
import Halving.CodesPlacements
import Halving.OrbitsBasic

/-!
# Diagonal codes on an ideal fibre

The names in a presentation are pulled back to the reference chain.
`rep i j a x` means that name `a` represents `x` after placement `i` at
term `j`. This is a partial relation on names. In particular we never
assume that every name is a member of the represented set.

The input about the same-generic action concerns just a *single name* at
one term. It says that the action of a divisible local rotation descends
to that of its restriction in the fibre group. No diagonal order or
simultaneous choice of representatives is part of the input.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

universe u v p d k x

variable {I : Type u} {h : I → ℕ} {m : ℕ} {N : Type v}

/-- Every coordinate in the code can be given by countable data.
The ordinal in `RootCode` is countable by `countable_cut`. The two
countability conditions are on the index sets of actual marker readings
and the sets of triples in the orbit records. -/
abbrev Code (h : I → ℕ) (m : ℕ) (N : Type v) :=
  RootCode × (ℕ → {c : LocalCode h m N // c.1.Countable ∧ c.2.Countable})

/-- In particular, a code queries at most countably many sites in total. -/
theorem code_countable_sites (c : Code h m N) : (⋃ j, (c.2 j).val.1).Countable :=
  Set.countable_iUnion fun j => (c.2 j).property.1

/-- Input data from the local representation and rotation action lemmas.
`W j` is the set of unpinned sites in the reference diagram at term `j`. -/
structure Presentation (h : I → ℕ) (m : ℕ) (N : Type v) (W : ℕ → Set I)
    (P : Type p) (D : Type d) (K : Type k) (X : Type x)
    [AddAction (Rotation h) N] [AddCommGroup K] [AddAction K X] where
  chains : Chains P D
  inhabited : Nonempty P
  marker : P → ℕ → Vector h m
  rep : P → ℕ → N → X → Prop
  covers : ∀ i j x, ∃ a, rep i j a x
  unique : ∀ {i j a x y}, rep i j a x → rep i j a y → x = y
  small : ∀ {i j a x}, rep i j a x → (exceptional h (W j) a).Countable
  same_rep : ∀ {i k j}, chains.term i j = chains.term k j →
    ∀ a x, rep i j a x ↔ rep k j a x
  same_marker : ∀ {i k j}, chains.term i j = chains.term k j →
    ∀ u ∈ W j, marker i j u = marker k j u
  descend : ∀ i j (g : Rotation h), On (W j) g →
    ∃ l : K, ∀ a x, rep i j a x → rep i j (((2 ^ m : ℕ) • g) +ᵥ a) (l +ᵥ x)

namespace Presentation

variable {W : ℕ → Set I} {P : Type p} {D : Type d} {K : Type k} {X : Type x}
variable [AddAction (Rotation h) N] [AddCommGroup K] [AddAction K X]
variable (t : Presentation h m N W P D K X)

/-- Agreement of a local record with the given pair at a particular placement. -/
def AtTerm (i : P) (j : ℕ) (x y : X) (c : LocalCode h m N) : Prop :=
  ∃ a b, t.rep i j a x ∧ t.rep i j b y ∧ c = record (W j) a b (t.marker i j)

/-- A single placement witnesses the entire code. -/
def Describes (x y : X) (c : Code h m N) : Prop :=
  ∃ i, c.1 = t.chains.rootsCode i ∧ ∀ j, t.AtTerm i j x y (c.2 j).val

theorem exists_code (x y : X) : ∃ c, t.Describes x y c := by
  obtain ⟨i⟩ := t.inhabited
  obtain ⟨a, ha⟩ := Classical.skolem.mp (fun j => t.covers i j x)
  obtain ⟨b, hb⟩ := Classical.skolem.mp (fun j => t.covers i j y)
  let c : Code h m N :=
    (t.chains.rootsCode i, fun j => ⟨record (W j) (a j) (b j) (t.marker i j),
      record_countable _ (t.small (ha j)) (t.small (hb j))⟩)
  exact ⟨c, i, rfl, fun j => ⟨a j, b j, ha j, hb j, rfl⟩⟩

/-- One common term and a common record there suffice. -/
theorem common_term {i k : P} {j : ℕ} {x y x' y' : X} {c : LocalCode h m N}
    (hd : t.chains.term i j = t.chains.term k j)
    (hc : t.AtTerm i j x y c) (hc' : t.AtTerm k j x' y' c) :
    ∃ l : K, l +ᵥ x = x' ∧ l +ᵥ y = y' := by
  obtain ⟨a, b, ha, hb, he⟩ := hc
  obtain ⟨a', b', ha', hb', he'⟩ := hc'
  obtain ⟨g, hw, hga, hgb⟩ := common_record (he.symm.trans he') (t.same_marker hd)
  obtain ⟨l, hl⟩ := t.descend i j g hw
  rw [← hga] at ha'
  rw [← hgb] at hb'
  exact ⟨l, t.unique (hl a x ha) ((t.same_rep hd _ _).mpr ha'),
    t.unique (hl b y hb) ((t.same_rep hd _ _).mpr hb')⟩

/-- No code can describe two pairs in distinct diagonal orbits. -/
theorem common_code {x y x' y' : X} {c : Code h m N}
    (hc : t.Describes x y c) (hc' : t.Describes x' y' c) :
    ∃ l : K, l +ᵥ x = x' ∧ l +ᵥ y = y' := by
  obtain ⟨i, hi, ha⟩ := hc
  obtain ⟨k, hk, hb⟩ := hc'
  obtain ⟨j, he⟩ := t.chains.tail_of_rootsCode_eq (hi.symm.trans hk)
  exact t.common_term (he j le_rfl) (ha j) (hb j)

/-- Minimize over the whole diagonal orbit, not just one pair. -/
def candidates (x y : X) : Set (Code h m N) :=
  {c | ∃ l : K, t.Describes (l +ᵥ x) (l +ᵥ y) c}

theorem candidates_nonempty (x y : X) : (t.candidates x y).Nonempty := by
  obtain ⟨c, hc⟩ := t.exists_code x y
  exact ⟨c, 0, by simpa using hc⟩

theorem common_candidate {x y x' y' : X} {c : Code h m N}
    (hc : c ∈ t.candidates x y) (hc' : c ∈ t.candidates x' y') :
    ∃ l : K, l +ᵥ x = x' ∧ l +ᵥ y = y' := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨k, hk⟩ := hc'
  obtain ⟨l, hx, hy⟩ := t.common_code hg hk
  exact ⟨-k + (l + g), by rw [add_vadd, add_vadd, hx, neg_vadd_vadd],
    by rw [add_vadd, add_vadd, hy, neg_vadd_vadd]⟩

theorem candidates_vadd (l : K) (x y : X) :
    t.candidates (l +ᵥ x) (l +ᵥ y) = t.candidates x y := by
  ext c
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g + l, by simpa only [add_vadd] using hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g - l, by simpa only [← add_vadd, sub_add_cancel] using hg⟩

variable (r : Code h m N → Code h m N → Prop) [IsWellOrder (Code h m N) r]

/-- The same well-order of the code set is supplied to every presentation. -/
noncomputable def least (x y : X) : Code h m N :=
  IsWellOrder.wf (r := r) |>.min _ (t.candidates_nonempty x y)

theorem least_mem (x y : X) : t.least r x y ∈ t.candidates x y :=
  IsWellOrder.wf (r := r) |>.min_mem _ (t.candidates_nonempty x y)

theorem min_eq {A : Type*} {R : A → A → Prop} (wf : WellFounded R)
    {S T : Set A} (hs : S.Nonempty) (ht : T.Nonempty) (eq : S = T) :
    wf.min S hs = wf.min T ht := by cases eq; rfl

/-- The resulting order labels have exactly the diagonal orbits as fibres. -/
noncomputable def orbitCode : OrbitCode K X (Code h m N) where
  code := t.least r
  exact_iff x y x' y' := by
    constructor
    · intro he
      exact t.common_candidate (t.least_mem r x y) (he.symm ▸ t.least_mem r x' y')
    · rintro ⟨l, rfl, rfl⟩
      exact min_eq IsWellOrder.wf _ _ (t.candidates_vadd l x y).symm

end Presentation
end Halving.Codes
