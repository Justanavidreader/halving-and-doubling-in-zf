/- Paper reference: Halving-and-doubling.latex, §2.
Labels determine positions and common subdiagrams are computed by joins. -/

import Halving.DiagramsCones
import Mathlib.Order.WithBot
import Mathlib.Order.Bounds.Basic

/-!
# The poset of labelled diagrams

A position names the entire subdiagram rooted there. The identity label
determines its position inside any fixed larger diagram. Thus all comparisons
above a common extension reduce to the prefix order on arrows.
-/

namespace Halving.Diagrams.Levels

universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- A level-preserving injection on the positions with the specified source. -/
structure Diagram (C : Levels.{u}) (h : I → ℕ) where
  level : ℕ
  lab : C.Arrow level → I
  inj : Function.Injective lab
  grade : ∀ a, h (lab a) = a.dst

namespace Diagram

variable (r : C.Diagram h)

/-- The entire label set, including the identity position. -/
def labels : Set I := Set.range r.lab

def root : I := r.lab ⟨r.level, C.one _⟩

theorem root_mem : r.root ∈ r.labels := ⟨_, rfl⟩

theorem root_level : h r.root = r.level := r.grade _

theorem bound : ∀ i ∈ r.labels, h i ≤ r.level := by
  rintro _ ⟨a, rfl⟩
  rw [r.grade]
  exact C.down a.val

/-- The arrow at the root of a subdiagram acts by prefixing the positions. -/
def sub (a : C.Arrow r.level) : C.Diagram h where
  level := a.dst
  lab x := r.lab (C.front a.val x)
  inj x y e := by
    have f := r.inj e
    exact le_antisymm ((C.front_le_iff _).mp f.le) ((C.front_le_iff _).mp f.ge)
  grade x := r.grade _

@[simp] theorem root_sub (a : C.Arrow r.level) : (r.sub a).root = r.lab a := by
  rcases a with ⟨k, a⟩
  change r.lab ⟨k, C.mul a (C.one k)⟩ = _
  rw [C.mul_one]

theorem sub_injective : Function.Injective r.sub := by
  intro a b e
  apply r.inj
  simpa only [root_sub] using congrArg root e

@[simp] theorem sub_one : r.sub ⟨r.level, C.one _⟩ = r := by
  cases r with
  | mk l lab inj grade =>
    simp [sub, front, one_mul]

theorem sub_sub (a : C.Arrow r.level) (b : C.Arrow a.dst) :
    (r.sub a).sub b = r.sub (C.front a.val b) := by
  simp [sub, front, assoc]

instance : PartialOrder (C.Diagram h) where
  le r s := ∃ a, r.sub a = s
  le_refl r := ⟨_, r.sub_one⟩
  le_trans r s t := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (r.sub_sub a b).symm⟩
  le_antisymm r s := by
    rintro ⟨a, rfl⟩ ⟨b, hb⟩
    have e : C.front a.val b = (⟨r.level, C.one _⟩ : C.Arrow r.level) :=
      r.sub_injective ((r.sub_sub a b).symm.trans (hb.trans r.sub_one.symm))
    have eq : a = ⟨r.level, C.one _⟩ := le_antisymm
      ((C.le_front a.val b).trans e.le) ⟨a.val, C.one_mul _⟩
    rw [eq, r.sub_one]

theorem le_iff {s : C.Diagram h} : r ≤ s ↔ ∃ a, r.sub a = s := Iff.rfl

theorem le_sub (a : C.Arrow r.level) : r ≤ r.sub a := ⟨a, rfl⟩

theorem sub_le_iff (a b : C.Arrow r.level) : r.sub a ≤ r.sub b ↔ a ≤ b := by
  constructor
  · rintro ⟨c, hc⟩
    have e := r.sub_injective ((r.sub_sub a c).symm.trans hc)
    exact (C.le_front a.val c).trans e.le
  · intro e
    obtain ⟨c, rfl⟩ := C.front_of_le e
    exact ⟨c, r.sub_sub a c⟩

theorem level_anti : Antitone (level (C := C) (h := h)) := by
  rintro r _ ⟨a, rfl⟩
  exact C.down a.val

theorem labels_anti : Antitone (labels (C := C) (h := h)) := by
  rintro r _ ⟨a, rfl⟩ _ ⟨x, rfl⟩
  exact ⟨C.front a.val x, rfl⟩

theorem root_injective : Set.InjOn root (Set.Ici r) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
  rw [root_sub, root_sub] at e
  exact congrArg r.sub (r.inj e)

/-- Positions above the root correspond to the weakenings, in both directions. -/
noncomputable def positions : C.Arrow r.level ≃o Set.Ici r :=
  { Equiv.ofBijective (fun a => (⟨r.sub a, r.le_sub a⟩ : Set.Ici r))
      ⟨fun _ _ e => r.sub_injective (congrArg Subtype.val e), by
        rintro ⟨s, a, rfl⟩
        exact ⟨a, rfl⟩⟩ with
    map_rel_iff' := r.sub_le_iff _ _ }

theorem mem_sub_iff (a b : C.Arrow r.level) : r.lab b ∈ (r.sub a).labels ↔ a ≤ b := by
  constructor
  · rintro ⟨x, hx⟩
    exact (C.le_front a.val x).trans (r.inj hx).le
  · intro e
    obtain ⟨x, rfl⟩ := C.front_of_le e
    exact ⟨x, rfl⟩

/-- Joins of positions give exact intersections of label sets. -/
theorem sub_inter {a b c : C.Arrow r.level} (j : Joins a b c) :
    (r.sub a).labels ∩ (r.sub b).labels = (r.sub c).labels := by
  ext i
  constructor
  · intro e
    obtain ⟨w, rfl⟩ := labels_anti (r.le_sub a) e.1
    exact (r.mem_sub_iff _ _).mpr (j.least ((r.mem_sub_iff _ _).mp e.1)
      ((r.mem_sub_iff _ _).mp e.2))
  · exact fun hi => ⟨labels_anti ((r.sub_le_iff _ _).mpr j.left) hi,
      labels_anti ((r.sub_le_iff _ _).mpr j.right) hi⟩

theorem sub_joins {a b c : C.Arrow r.level} (j : Joins a b c) :
    Joins (r.sub a) (r.sub b) (r.sub c) := by
  refine ⟨(r.sub_le_iff _ _).mpr j.left, (r.sub_le_iff _ _).mpr j.right, ?_⟩
  intro s hs ht
  obtain ⟨z, rfl⟩ := (r.le_iff).mp ((r.le_sub a).trans hs)
  exact (r.sub_le_iff _ _).mpr (j.least ((r.sub_le_iff _ _).mp hs)
    ((r.sub_le_iff _ _).mp ht))

theorem join_of_overlap (joins : C.HasJoins) {s t : C.Diagram h} (rs : r ≤ s) (rt : r ≤ t)
    (overlap : (s.labels ∩ t.labels).Nonempty) :
    ∃ w, Joins s t w ∧ s.labels ∩ t.labels = w.labels := by
  obtain ⟨a, rfl⟩ := rs
  obtain ⟨b, rfl⟩ := rt
  obtain ⟨x, e, f⟩ := overlap
  obtain ⟨w, rfl⟩ := labels_anti (r.le_sub a) e
  obtain ⟨c, j⟩ := joins a b w ((r.mem_sub_iff _ _).mp e) ((r.mem_sub_iff _ _).mp f)
  exact ⟨_, r.sub_joins j, r.sub_inter j⟩

end Diagram

/-- A top condition with no labels is convenient for the forcing language. -/
abbrev Condition (C : Levels.{u}) (h : I → ℕ) := WithTop (C.Diagram h)

/-- The index and marker conditions are ordered independently. -/
abbrev Pair (C : Levels.{u}) (h : I → ℕ) (t : J → ℕ) := C.Condition h × C.Condition t

namespace Condition

def labels : C.Condition h → Set I := WithTop.recTopCoe ∅ Diagram.labels

@[simp] theorem labels_top : labels (⊤ : C.Condition h) = ∅ := rfl

@[simp] theorem labels_coe (r : C.Diagram h) : labels (r : C.Condition h) = r.labels := rfl

theorem labels_anti : Antitone (labels (C := C) (h := h)) := by
  intro r s a
  induction s using WithTop.recTopCoe with
  | top => exact Set.empty_subset _
  | coe s =>
    obtain ⟨r, rfl, e⟩ := WithTop.le_coe_iff.mp a
    exact Diagram.labels_anti e

theorem join_of_overlap (joins : C.HasJoins) {r s t : C.Condition h} (rs : r ≤ s) (rt : r ≤ t)
    (overlap : (labels s ∩ labels t).Nonempty) :
    ∃ w, Joins s t w ∧ labels s ∩ labels t = labels w := by
  induction s using WithTop.recTopCoe with
  | top => exact (Set.not_nonempty_empty (overlap.mono Set.inter_subset_left)).elim
  | coe s =>
    induction t using WithTop.recTopCoe with
    | top => exact (Set.not_nonempty_empty (overlap.mono Set.inter_subset_right)).elim
    | coe t =>
      obtain ⟨r, rfl, a⟩ := WithTop.le_coe_iff.mp rs
      obtain ⟨w, j, k⟩ := r.join_of_overlap joins a (WithTop.coe_le_coe.mp rt) overlap
      refine ⟨w, ⟨WithTop.coe_le_coe.mpr j.left, WithTop.coe_le_coe.mpr j.right, ?_⟩, k⟩
      intro u hu hv
      induction u using WithTop.recTopCoe with
      | top => exact le_top
      | coe u =>
        exact WithTop.coe_le_coe.mpr (j.least (WithTop.coe_le_coe.mp hu) (WithTop.coe_le_coe.mp hv))


/-- If the intersection is empty the join is the added top condition. -/
theorem intersect (joins : C.HasJoins) {r s t : C.Condition h} (rs : r ≤ s) (rt : r ≤ t) :
    ∃ w, Joins s t w ∧ labels s ∩ labels t = labels w := by
  by_cases e : (labels s ∩ labels t).Nonempty
  · exact join_of_overlap joins rs rt e
  refine ⟨⊤, ⟨le_top, le_top, ?_⟩, Set.not_nonempty_iff_eq_empty.mp e⟩
  intro u a b
  induction u using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe u =>
    exact (e ⟨u.root, labels_anti a u.root_mem, labels_anti b u.root_mem⟩).elim

theorem isLUB (joins : C.HasJoins) {r s t : C.Condition h} (rs : r ≤ s) (rt : r ≤ t) :
    ∃ w, IsLUB ({s,t} : Set (C.Condition h)) w := by
  obtain ⟨w, j, _⟩ := intersect joins rs rt
  refine ⟨w, ?_, fun _ hu => j.least (hu (by simp)) (hu (by simp))⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact j.left
  · exact (Set.mem_singleton_iff.mp hx).symm ▸ j.right

end Condition

/-- The two-coordinate version used by restriction to a smaller cone. -/
theorem pair_lub (joins : C.HasJoins) {r s t : C.Pair h t} (rs : r ≤ s) (rt : r ≤ t) :
    ∃ w, IsLUB ({s,t} : Set (C.Pair h _)) w := by
  obtain ⟨x, j, _⟩ := Condition.intersect joins rs.1 rt.1
  obtain ⟨y, k, _⟩ := Condition.intersect joins rs.2 rt.2
  refine ⟨(x,y), ?_, ?_⟩
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact ⟨j.left, k.left⟩
    · rw [Set.mem_singleton_iff.mp hu]
      exact ⟨j.right, k.right⟩
  · intro u hu
    have a : s ≤ u := hu (by simp)
    have b : t ≤ u := hu (by simp)
    exact ⟨j.least a.1 b.1, k.least a.2 b.2⟩

end Halving.Diagrams.Levels
