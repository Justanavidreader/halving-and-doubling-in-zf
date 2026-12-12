/- Paper reference: Halving-and-doubling.latex, §4.
A level-one marker orients successor edges into a matching. -/

import Halving.Matching
import Halving.CyclesBasic
import Mathlib.Logic.Equiv.Set

/-!
# The witness and the matching given by one marker

We distinguish the external coordinates `Point h` from the actual pairs
of a label and a set of labels in Section 4. A single marker of level one
orients the successor edges which form a matching on these pairs.
-/

namespace Halving.Cycles

universe u v w

variable {I : Type u} {S : Type v} {L : Type w} {h : I → ℕ} {t : S → ℕ}

/-- Successor within one cycle. -/
def next (x : Point h) : Point h := ⟨x.1, x.2 + 1⟩

/-- Predecessor within one cycle. -/
def prev (x : Point h) : Point h := ⟨x.1, x.2 - 1⟩

@[simp] theorem next_prev (x : Point h) : next (prev x) = x := by
  exact congrArg (Sigma.mk x.1) (sub_add_cancel x.2 1)

@[simp] theorem prev_next (x : Point h) : prev (next x) = x := by
  exact congrArg (Sigma.mk x.1) (add_sub_cancel_right x.2 1)

/-- The residue test at a marker, valid also when the marker lies above the site. -/
def Marked (f : Table h t) (s : S) (x : Point h) : Prop :=
  reduce _ (t s) x.2 = f x.1 s

/-- A marked point is the first member of a pair. -/
def Edge (f : Table h t) (s : S) (x y : Point h) : Prop :=
  Marked f s x ∧ next x = y

private theorem toggle {m : ℕ} (hm : m = 1) (a b : C m) :
    a + 1 = b ↔ ¬a = b := by
  subst m
  exact (by decide : ∀ a b : C 1, a + 1 = b ↔ ¬a = b) a b

theorem marked_next_iff (f : Table h t) (pos : ∀ i, 0 < h i) {s : S} (hs : t s = 1)
    (x : Point h) : Marked f s (next x) ↔ ¬Marked f s x := by
  change reduce _ (t s) (x.2 + 1) = f x.1 s ↔ ¬reduce _ (t s) x.2 = f x.1 s
  rw [map_add, map_one]
  exact toggle (by rw [hs, min_eq_right (pos x.1)]) _ _

theorem edge_matching (f : Table h t) (pos : ∀ i, 0 < h i) {s : S} (hs : t s = 1) :
    IsOrientedMatching (Edge f s) where
  asymm := by
    rintro x _ ⟨hx, rfl⟩ ⟨hy, _⟩
    exact (marked_next_iff f pos hs x).mp hy hx
  unique := by
    intro x
    by_cases hx : Marked f s x
    · refine ⟨next x, .inl ⟨hx, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hy, hyx⟩)
      · rfl
      · exact ((marked_next_iff f pos hs y).mp (hyx.symm ▸ hx) hy).elim
    · have hp : Marked f s (prev x) := by
        by_contra hn
        exact hx (by simpa using (marked_next_iff f pos hs (prev x)).mpr hn)
      refine ⟨prev x, .inr ⟨hp, next_prev x⟩, ?_⟩
      rintro y (⟨hy, _⟩ | ⟨_, hyx⟩)
      · exact (hx hy).elim
      · rw [← hyx, prev_next]

/-- The density property used at each site, restricted to markers of its own height. -/
def Rich (f : Table h t) : Prop :=
  ∀ i (k : C (h i)), ∃ s, t s = h i ∧ Marked f s ⟨i, k⟩

/-- The set of marker labels `Yᵢₖ`. -/
def Y (a : I ⊕ S → L) (f : Table h t) (x : Point h) : Set L :=
  {u | ∃ s, t s = h x.1 ∧ Marked f s x ∧ a (.inr s) = u}

/-- The pair `xᵢₖ`. -/
def code (a : I ⊕ S → L) (f : Table h t) (x : Point h) : L × Set L :=
  (a (.inl x.1), Y a f x)

/-- The actual carrier `X_*` of Section 4. -/
def Xstar (a : I ⊕ S → L) (f : Table h t) : Set (L × Set L) :=
  Set.range (code a f)

variable {a : I ⊕ S → L} {f : Table h t}

theorem code_injective (ha : Function.Injective a) (hf : Rich f) :
    Function.Injective (code a f) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ e
  have hi : i = j := Sum.inl.inj (ha (congrArg Prod.fst e))
  subst j
  have ey : Y a f ⟨i, k⟩ = Y a f ⟨i, l⟩ := congrArg Prod.snd e
  obtain ⟨s, hs, hk⟩ := hf i k
  have hmem : a (.inr s) ∈ Y a f ⟨i, l⟩ := ey ▸
    (show a (.inr s) ∈ Y a f ⟨i, k⟩ from ⟨s, hs, hk, rfl⟩)
  obtain ⟨r, _, hl, he⟩ := hmem
  have hrs : r = s := Sum.inr.inj (ha he)
  subst r
  exact congrArg (Sigma.mk i) (reduce_injective hs.ge (hk.trans hl.symm))

/-- External enumeration of the carrier by the cycle coordinates. -/
noncomputable def presentation (ha : Function.Injective a) (hf : Rich f) :
    Point h ≃ Xstar a f :=
  Equiv.ofInjective _ (code_injective ha hf)

theorem infinite_Xstar (ha : Function.Injective a) (hf : Rich f)
    (unbounded : ∀ n, ∃ i, n < h i) : Infinite (Xstar a f) := by
  have : Infinite (Point h) := infinite_point unbounded
  exact Infinite.of_injective _ (presentation ha hf).injective

/-- The graph on actual coded points. Its definition uses no inverse enumeration. -/
def CodeEdge (a : I ⊕ S → L) (f : Table h t) (s : S) (p q : Xstar a f) : Prop :=
  ∃ x y, Edge f s x y ∧ code a f x = p.val ∧ code a f y = q.val

theorem codeEdge_iff (ha : Function.Injective a) (hf : Rich f) (s : S) (x y : Point h) :
    CodeEdge a f s (presentation ha hf x) (presentation ha hf y) ↔ Edge f s x y := by
  constructor
  · rintro ⟨u, v, huv, eu, ev⟩
    exact code_injective ha hf eu ▸ code_injective ha hf ev ▸ huv
  · exact fun hxy => ⟨x, y, hxy, rfl, rfl⟩

theorem marker_matching (ha : Function.Injective a) (hf : Rich f)
    (pos : ∀ i, 0 < h i) {s : S} (hs : t s = 1) :
    IsOrientedMatching (CodeEdge a f s) where
  asymm := by
    intro p q
    obtain ⟨x, rfl⟩ := (presentation ha hf).surjective p
    obtain ⟨y, rfl⟩ := (presentation ha hf).surjective q
    rw [codeEdge_iff, codeEdge_iff]
    exact fun he => (edge_matching f pos hs).asymm he
  unique := by
    intro p
    obtain ⟨x, rfl⟩ := (presentation ha hf).surjective p
    obtain ⟨y, hy, hu⟩ := (edge_matching f pos hs).unique x
    refine ⟨presentation ha hf y, ?_, ?_⟩
    · simpa only [codeEdge_iff] using hy
    · intro q
      obtain ⟨z, rfl⟩ := (presentation ha hf).surjective q
      simp only [codeEdge_iff]
      exact fun hz => congrArg (presentation ha hf) (hu z hz)

end Halving.Cycles
