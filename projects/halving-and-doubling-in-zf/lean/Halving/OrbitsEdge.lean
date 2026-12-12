/- Paper reference: Halving-and-doubling.latex, §7.1.
The least diagonal orbit gives a bijection between paired orbits of equal stabilizer. -/

import Halving.OrbitsOrder

/-!
The equivariant edge rule in Section 7. The same well-order and ordinal table
are used under all changes of presentation. The proof works on arbitrary
point sets without a finiteness or countability restriction on orbits.
-/

namespace Halving.OrbitCode

universe u v w u' v'

open AddAction

variable {K : Type u} {X : Type v} {C : Type w} [AddCommGroup K] [AddAction K X]
    (c : OrbitCode K X C) {r : C → C → Prop} [IsWellOrder C r]
    (book : OrdinalPairings (Ordinal.type r))

/-- One diagonal orbit is least among those joining the two point orbits. -/
def First (r : C → C → Prop) (x y : X) : Prop :=
  ∀ a b, c.point a = c.point x → c.point b = c.point y → ¬r (c.code a b) (c.code x y)

private theorem first_exists (r : C → C → Prop) [IsWellOrder C r] (x y : X) :
    ∃ a b, c.point a = c.point x ∧ c.point b = c.point y ∧ c.First r a b := by
  let S : Set C := {z | ∃ a b, c.point a = c.point x ∧ c.point b = c.point y ∧ c.code a b = z}
  have hS : S.Nonempty := ⟨_, x, y, rfl, rfl, rfl⟩
  have wf : WellFounded r := IsWellOrder.wf
  obtain ⟨a, b, ha, hb, h⟩ := wf.min_mem S hS
  refine ⟨a, b, ha, hb, ?_⟩
  intro i j hi hj
  rw [h]
  exact wf.not_lt_min S ⟨i, j, hi.trans ha, hj.trans hb, rfl⟩

private theorem first_unique {x y a b : X} (hxy : c.First r x y) (hab : c.First r a b)
    (ha : c.point a = c.point x) (hb : c.point b = c.point y) : c.code a b = c.code x y := by
  rcases trichotomous_of r (c.code a b) (c.code x y) with h | h | h
  · exact (hxy a b ha hb h).elim
  · exact h
  · exact (hab x y ha.symm hb.symm h).elim

/-- Pair the point orbits within each stabilizer class and then use the first
diagonal orbit to identify the two matched orbits. -/
def edge (x y : X) : Prop :=
  stabilizer K x = stabilizer K y ∧
  book.onSet (c.fibre x) (c.point x) (c.point y) ∧ c.First r x y

/-- The finite multiplicities at all occupied stabilizers are even. -/
def EvenMultiplicity : Prop := ∀ x : X, Even (Nat.card (c.fibre x))

theorem edge_vadd (k : K) (x y : X) :
    c.edge book (k +ᵥ x) (k +ᵥ y) ↔ c.edge book x y := by
  have hx := c.stabilizer_eq (c.point_vadd k x)
  have hy := c.stabilizer_eq (c.point_vadd k y)
  simp only [edge, First, c.point_vadd, c.code_vadd, hx, hy, c.fibre_eq hx]

private theorem edge_exists {x y : X} (hs : stabilizer K x = stabilizer K y)
    (ho : book.onSet (c.fibre x) (c.point x) (c.point y)) :
    (∃ z, c.edge book x z) ∧ (∃ z, c.edge book z y) := by
  obtain ⟨a, b, ha, hb, hab⟩ := c.first_exists r x y
  have h : c.edge book a b := by
    have sa := c.stabilizer_eq ha
    have sb := c.stabilizer_eq hb
    refine ⟨sa.trans (hs.trans sb.symm), ?_, hab⟩
    rw [ha, hb, c.fibre_eq sa]
    exact ho
  obtain ⟨k, hk⟩ := (c.point_eq_iff a x).mp ha
  obtain ⟨l, hl⟩ := (c.point_eq_iff b y).mp hb
  constructor
  · exact ⟨_, hk ▸ (c.edge_vadd book k a b).mpr h⟩
  · exact ⟨_, hl ▸ (c.edge_vadd book l a b).mpr h⟩

private theorem mate_exists (h : c.EvenMultiplicity) (x : X) :
    ∃ y, c.edge book x y ∨ c.edge book y x := by
  obtain ⟨i, hi, _⟩ := book.onSet_unique (h x) (c.point_mem_fibre x)
  have him : i ∈ c.fibre x := by
    rcases hi with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> exact h
  obtain ⟨y, rfl, hy⟩ := him
  rcases hi with hxy | hyx
  · obtain ⟨z, hz⟩ := (c.edge_exists book hy.symm hxy).1
    exact ⟨z, Or.inl hz⟩
  · rw [← c.fibre_eq hy] at hyx
    obtain ⟨z, hz⟩ := (c.edge_exists book hy hyx).2
    exact ⟨z, Or.inr hz⟩

private theorem project_mate {x y : X} (h : c.edge book x y ∨ c.edge book y x) :
    book.onSet (c.fibre x) (c.point x) (c.point y) ∨
    book.onSet (c.fibre x) (c.point y) (c.point x) := by
  rcases h with ⟨_, ho, _⟩ | ⟨hs, ho, _⟩
  · exact Or.inl ho
  · rw [c.fibre_eq hs] at ho
    exact Or.inr ho

private theorem mate_unique (h : c.EvenMultiplicity) {x y z : X}
    (hy : c.edge book x y ∨ c.edge book y x)
    (hz : c.edge book x z ∨ c.edge book z x) : y = z := by
  have eq : c.point y = c.point z :=
    (book.onSet_unique (h x) (c.point_mem_fibre x)).unique
      (c.project_mate book hy) (c.project_mate book hz)
  rcases hy with ⟨sy, oy, my⟩ | ⟨sy, oy, my⟩ <;>
    rcases hz with ⟨sz, oz, mz⟩ | ⟨sz, oz, mz⟩
  · obtain ⟨k, hk, hyz⟩ := (c.exact_iff x y x z).mp (c.first_unique mz my rfl eq)
    have hky : k ∈ stabilizer K y := sy ▸ (show k ∈ stabilizer K x from hk)
    exact (mem_stabilizer_iff.mp hky).symm.trans hyz
  · rw [c.fibre_eq sz, ← eq] at oz
    exact (book.onSet_asymm (h x) oy oz).elim
  · rw [c.fibre_eq sy, eq] at oy
    exact (book.onSet_asymm (h x) oz oy).elim
  · obtain ⟨k, hyz, hk⟩ := (c.exact_iff y x z x).mp (c.first_unique mz my eq rfl)
    have hky : k ∈ stabilizer K y := sy.symm ▸ (show k ∈ stabilizer K x from hk)
    exact (mem_stabilizer_iff.mp hky).symm.trans hyz

/-- The orbit-multiplicity criterion gives a matching by one fixed edge rule. -/
theorem edge_matching (h : c.EvenMultiplicity) : IsOrientedMatching (c.edge book) := by
  constructor
  · rintro x y ⟨_, ho, _⟩ ⟨hs, hr, _⟩
    rw [c.fibre_eq hs] at hr
    exact book.onSet_asymm (h x) ho hr
  · intro x
    obtain ⟨y, hy⟩ := c.mate_exists book h x
    exact ⟨y, hy, fun _ hz => c.mate_unique book h hz hy⟩

/-- Naturality even when the rotations and the carrier are both relabelled.
Only the labels of the diagonal orbits, their order and the ordinal table
are kept fixed. -/
theorem edge_transport {L : Type u'} {Y : Type v'} [AddCommGroup L] [AddAction L Y]
    (d : OrbitCode L Y C) (e : X ≃ Y) (φ : K ≃+ L)
    (he : ∀ k x, e (k +ᵥ x) = φ k +ᵥ e x)
    (hc : ∀ x y, d.code (e x) (e y) = c.code x y) (x y : X) :
    d.edge book (e x) (e y) ↔ c.edge book x y := by
  have hp (a : X) : d.point (e a) = c.point a := hc a a
  have hs (a b : X) :
      stabilizer L (e a) = stabilizer L (e b) ↔ stabilizer K a = stabilizer K b := by
    rw [SetLike.ext_iff, SetLike.ext_iff, ← φ.toEquiv.forall_congr_right]
    have he' (k : K) (x : X) : e (k +ᵥ x) = φ.toEquiv k +ᵥ e x := he k x
    simp only [mem_stabilizer_iff, ← he', e.injective.eq_iff]
  have hf : d.fibre (e x) = c.fibre x := by
    ext i
    simp only [fibre, Set.mem_ofPred_eq]
    rw [← e.exists_congr_right]
    simp only [hp, hs]
  rw [edge, edge, hs, hf, hp, hp]
  have hm : d.First r (e x) (e y) ↔ c.First r x y := by
    unfold First
    rw [← e.forall_congr_right]
    apply forall_congr'
    intro a
    rw [← e.forall_congr_right]
    simp only [hp, hc]
  rw [hm]

end Halving.OrbitCode
