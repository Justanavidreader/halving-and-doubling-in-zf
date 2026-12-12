/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7, (6).
Root labels on cofinal chains admit a common separating cutoff. -/

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Comparing transported cofinal chains

In §7 the positions after a given term are fixed before relabelling. Accordingly
a common term at the same index forces agreement of the two tails. All chains
eventually enter one countable upper cone, on which the two root labels
determine a diagram. We use the whole cone for the countable supremum argument.
The least separating ordinal is intrinsic even though the cone need not be.
-/

namespace Halving.Codes

open Ordinal

universe p q d e u v

/-- A countable ordinal. -/
noncomputable abbrev Cut := Set.Iio (ω₁ : Ordinal.{0})

/-- The initial segment, as a set of bit positions. -/
theorem countable_cut (a : Cut) : Countable (Set.Iio a) := by
  let := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  exact Function.Injective.countable
    (f := fun i : Set.Iio a => (⟨i.val.val, i.property⟩ : Set.Iio a.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iio a.val => x.val) h)))

/-- The two sequences of root labels, restricted to a common countable ordinal. -/
abbrev RootCode := Σ a : Cut, ℕ → Set.Iio a → Bool × Bool

/-- Agreement off some initial segment of the natural numbers. -/
def TailEq {A : Type*} (f g : ℕ → A) : Prop :=
  ∃ n, ∀ j ≥ n, f j = g j

/-- A family of placements of the same cofinal sequence. The set
`cone` is used only in the proof that there is a separating ordinal. -/
structure Chains (P : Type p) (D : Type d) where
  term : P → ℕ → D
  cone : Set D
  count : cone.Countable
  enters : ∀ i, ∃ n, ∀ j ≥ n, term i j ∈ cone
  suffix : ∀ {i k n}, term i n = term k n → ∀ j ≥ n, term i j = term k j
  bits : D → Cut → Bool × Bool
  roots : Set.InjOn bits cone

/-- Injectivity of the two generic labels before truncation
follows from injectivity of each root label and recovery of the diagram
from its two root indices on a common cone. -/
theorem paired_roots_injective {D : Type d} {U : Type u} {V : Type v} {s : Set D}
    {root : D → U × V} (hr : Set.InjOn root s)
    {a : U → Cut → Bool} {b : V → Cut → Bool}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Set.InjOn (fun d i => (a (root d).1 i, b (root d).2 i)) s := by
  intro x hx y hy h
  exact hr hx hy (Prod.ext (ha (funext fun i => congrArg Prod.fst (congrFun h i)))
    (hb (funext fun i => congrArg Prod.snd (congrFun h i))))

/-- One countable ordinal distinguishes all members of a countable family
of distinct pairs of labels. No countability of the full label set is needed. -/
theorem exists_truncation {A : Type*} [Countable A] (f : A → Cut → Bool × Bool)
    (hf : Function.Injective f) :
    ∃ a : Cut, Function.Injective (fun x i => f x (i : Set.Iio a).val) := by
  classical
  let B := {z : A × A // z.1 ≠ z.2}
  have diff (z : B) : ∃ i, f z.val.1 i ≠ f z.val.2 i := by
    by_contra! h
    exact z.property (hf (funext h))
  let i (z : B) := (diff z).choose
  let b (z : B) := Order.succ (i z).val
  have small (z : B) : b z < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt (i z).property
  let a : Cut := ⟨⨆ z, b z, Ordinal.iSup_lt_omega_one small⟩
  refine ⟨a, ?_⟩
  intro x y h
  by_contra hxy
  let z : B := ⟨(x,y), hxy⟩
  have hi : (i z).val < a.val := lt_of_lt_of_le (Order.lt_succ (i z).val) (Ordinal.le_iSup b z)
  exact (diff z).choose_spec (congrFun h ⟨i z, hi⟩)

namespace Chains

variable {P : Type p} {Q : Type q} {D : Type d} {E : Type e}
variable (t : Chains P D)

/-- Eventual equality of the placed sequences. -/
def tailSetoid : Setoid P where
  r i k := TailEq (t.term i) (t.term k)
  iseqv := {
    refl := fun _ => ⟨0, fun _ _ => rfl⟩
    symm := by
      rintro _ _ ⟨n, h⟩
      exact ⟨n, fun j hj => (h j hj).symm⟩
    trans := by
      rintro _ _ _ ⟨m, h⟩ ⟨n, g⟩
      exact ⟨max m n, fun j hj =>
        (h j (le_trans (le_max_left _ _) hj)).trans (g j (le_trans (le_max_right _ _) hj))⟩
  }

/-- A class is specified by an index and the diagram there of a representative
whose sequence has reached the countable cone. -/
theorem countable_tails : Countable (Quotient t.tailSetoid) := by
  classical
  let := t.count.to_subtype
  let n (x : Quotient t.tailSetoid) := (t.enters x.out).choose
  let key (x : Quotient t.tailSetoid) : ℕ × t.cone :=
    (n x, ⟨t.term x.out (n x), (t.enters x.out).choose_spec _ le_rfl⟩)
  apply Function.Injective.countable (f := key)
  intro x y h
  have hn : n x = n y := congrArg Prod.fst h
  have hd : t.term x.out (n x) = t.term y.out (n y) :=
    congrArg (fun z => z.2.val) h
  rw [← hn] at hd
  have eq : Quotient.mk t.tailSetoid x.out = Quotient.mk t.tailSetoid y.out :=
    Quotient.sound (show TailEq (t.term x.out) (t.term y.out) from ⟨n x, t.suffix hd⟩)
  exact x.out_eq.symm.trans (eq.trans y.out_eq)

/-- Read the two generic labels at each pair of roots. -/
def read (a : Cut) (i : P) (n : ℕ) (b : Set.Iio a) : Bool × Bool :=
  t.bits (t.term i n) b.val

/-- The test for a cutoff refers only to the actual sequences. -/
def separates (a : Cut) : Prop :=
  ∀ i k, TailEq (t.read a i) (t.read a k) → TailEq (t.term i) (t.term k)

theorem exists_separator : {a | t.separates a}.Nonempty := by
  let := t.count.to_subtype
  obtain ⟨a, ha⟩ := exists_truncation (fun x : t.cone => t.bits x.val)
    (fun x y h => Subtype.ext (t.roots x.property y.property h))
  refine ⟨a, ?_⟩
  rintro i k ⟨n, hn⟩
  obtain ⟨u, hu⟩ := t.enters i
  obtain ⟨v, hv⟩ := t.enters k
  let j := max n (max u v)
  have hj : t.read a i j = t.read a k j := hn _ (le_max_left _ _)
  have hi := hu j (le_trans (le_max_left _ _) (le_max_right _ _))
  have hk := hv j (le_trans (le_max_right _ _) (le_max_right _ _))
  have eq : t.term i j = t.term k j :=
    congrArg Subtype.val (ha (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hk⟩) hj)
  exact ⟨j, t.suffix eq⟩

/-- The least separating ordinal. -/
noncomputable def cutoff : Cut :=
  wellFounded_lt.min _ t.exists_separator

theorem cutoff_separates : t.separates t.cutoff :=
  wellFounded_lt.min_mem _ t.exists_separator

theorem cutoff_le {a : Cut} (ha : t.separates a) : t.cutoff ≤ a :=
  WellFoundedLT.min_le (show a ∈ {a | t.separates a} from ha)

noncomputable def rootsCode (i : P) : RootCode :=
  ⟨t.cutoff, t.read t.cutoff i⟩

theorem tail_of_rootsCode_eq {i k : P} (h : t.rootsCode i = t.rootsCode k) :
    TailEq (t.term i) (t.term k) := by
  have hh : t.read t.cutoff i = t.read t.cutoff k := eq_of_heq (Sigma.mk.inj h).2
  exact t.cutoff_separates i k ⟨0, fun j _ => congrFun hh j⟩

/-- Relabelling the diagrams and transporting the generics moves the placements,
preserves equality of diagrams and leaves their paired root readings unchanged. -/
structure Transport (s : Chains Q E) where
  place : P ≃ Q
  diagram : ∀ i k j, s.term (place i) j = s.term (place k) j ↔ t.term i j = t.term k j
  labels : ∀ i j, s.bits (s.term (place i) j) = t.bits (t.term i j)

namespace Transport

variable {t} {s : Chains Q E} (h : t.Transport s)

theorem tail_iff (i k : P) :
    TailEq (s.term (h.place i)) (s.term (h.place k)) ↔ TailEq (t.term i) (t.term k) := by
  simp only [TailEq, h.diagram]

theorem read_eq (a : Cut) (i : P) : s.read a (h.place i) = t.read a i := by
  funext j b
  exact congrFun (h.labels i j) b.val

include h in
theorem separates_iff (a : Cut) : s.separates a ↔ t.separates a := by
  constructor
  · intro hs i k h'
    apply (h.tail_iff i k).mp
    apply hs
    rwa [h.read_eq, h.read_eq]
  · intro ht i' k' h'
    obtain ⟨i, rfl⟩ := h.place.surjective i'
    obtain ⟨k, rfl⟩ := h.place.surjective k'
    rw [h.read_eq, h.read_eq] at h'
    exact (h.tail_iff i k).mpr (ht i k h')

include h in
theorem cutoff_eq : s.cutoff = t.cutoff :=
  le_antisymm (s.cutoff_le ((h.separates_iff _).mpr t.cutoff_separates))
    (t.cutoff_le ((h.separates_iff _).mp s.cutoff_separates))

theorem rootsCode_eq (i : P) : s.rootsCode (h.place i) = t.rootsCode i := by
  unfold rootsCode
  rw [h.cutoff_eq, h.read_eq]

end Transport
end Chains
end Halving.Codes
