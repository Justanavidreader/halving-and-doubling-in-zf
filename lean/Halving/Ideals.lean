/- Paper reference: Halving-and-doubling.latex, §5.2, (3).
The ideal of conditions representing a point is unchanged under strengthening. -/

import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.UpperLower.Basic

/-!
# Ideals of local representations

The indexing poset is the cone below a fixed condition. Smaller conditions are
stronger, and each strengthening induces an injection on the represented sets.
The intersection hypothesis only asks for a common representation on *some*
common weaker condition. Whenever an actual least upper bound exists, the
intersection of the images is precisely its image.
-/

namespace Halving

universe u v w

/-- A countable cofinal sequence starting at a condition with countably many
weakenings in the ideal. The latter is stronger than countable cofinality. -/
structure CofinalChain {D : Type u} [PartialOrder D] (I : Set D) where
  seq : ℕ → D
  seq_mem : ∀ j, seq j ∈ I
  mono : Monotone seq
  cofinal : ∀ d ∈ I, ∃ j, d ≤ seq j
  count : {d | d ∈ I ∧ seq 0 ≤ d}.Countable

/-- Local representations, their inclusions and the intersection lemma. -/
structure LocalSystem (D : Type u) [PartialOrder D] (X : D → Type v) where
  incl : ∀ {r s : D}, r ≤ s → X s → X r
  inj : ∀ {r s : D} (a : r ≤ s), Function.Injective (incl a)
  incl_refl : ∀ {r : D} (x : X r), incl le_rfl x = x
  incl_trans : ∀ {r s t : D} (a : r ≤ s) (b : s ≤ t) (x : X t),
    incl a (incl b x) = incl (a.trans b) x
  inter : ∀ {r s t : D} (a : r ≤ s) (b : r ≤ t) (x : X s) (y : X t),
    incl a x = incl b y →
    ∃ u, ∃ (c : s ≤ u) (d : t ≤ u) (z : X u), incl c z = x ∧ incl d z = y

namespace LocalSystem

variable {D : Type u} [PartialOrder D] {X : D → Type v} (F : LocalSystem D X)
variable {r s t u : D} {I : Set D}

theorem range_inter (a : r ≤ s) (b : r ≤ t) (c : r ≤ u)
    (lub : IsLUB ({s, t} : Set D) u) :
    Set.range (F.incl a) ∩ Set.range (F.incl b) = Set.range (F.incl c) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, z, hz⟩
    obtain ⟨w, hsw, htw, v, hv, _⟩ := F.inter a b y z hz.symm
    have huw : u ≤ w := lub.2 (by
      intro d hd
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact hsw
      · exact (Set.mem_singleton_iff.mp hd).symm ▸ htw)
    exact ⟨F.incl huw v, by rw [F.incl_trans, ← hv, F.incl_trans]⟩
  · rintro ⟨y, rfl⟩
    have hsu : s ≤ u := lub.1 (by simp)
    have htu : t ≤ u := lub.1 (by simp)
    exact ⟨⟨F.incl hsu y, F.incl_trans a hsu y⟩,
      ⟨F.incl htu y, F.incl_trans b htu y⟩⟩

/-- The element admits a representation at the weaker condition. -/
def Descends (x : X r) (h : r ≤ s) : Prop :=
  ∃ y : X s, F.incl h y = x

/-- Take the downward closure of all the positions where the element descends. -/
def ideal (r : D) (x : X r) : Set D :=
  {t | ∃ s, ∃ h : r ≤ s, t ≤ s ∧ F.Descends x h}

theorem descends_iff (x : X r) (h : r ≤ s) :
    F.Descends x h ↔ s ∈ F.ideal r x := by
  constructor
  · exact fun hx => ⟨s, h, le_rfl, hx⟩
  · rintro ⟨u, a, b, y, hy⟩
    exact ⟨F.incl b y, (F.incl_trans h b y).trans hy⟩

theorem self_mem (x : X r) : r ∈ F.ideal r x :=
  (F.descends_iff x le_rfl).mp ⟨x, F.incl_refl x⟩

theorem ideal_nonempty (x : X r) : (F.ideal r x).Nonempty := ⟨r, F.self_mem x⟩

theorem ideal_lower (x : X r) : IsLowerSet (F.ideal r x) := by
  rintro _ _ h ⟨t, ht, hst, y⟩
  exact ⟨t, ht, h.trans hst, y⟩

theorem ideal_directed (x : X r) : DirectedOn (· ≤ ·) (F.ideal r x) := by
  rintro s ⟨s', a, e, y, hy⟩ t ⟨t', b, f, z, hz⟩
  obtain ⟨u, c, d, w, hw, _⟩ := F.inter a b y z (hy.trans hz.symm)
  refine ⟨u, (F.descends_iff x (a.trans c)).mp ⟨w, ?_⟩, e.trans c, f.trans d⟩
  rw [← F.incl_trans a c, hw, hy]

/-- Strengthening preserves the entire ideal. For the forward direction we
intersect the new representation with the original position. -/
theorem ideal_incl (a : r ≤ s) (x : X s) : F.ideal r (F.incl a x) = F.ideal s x := by
  ext t
  constructor
  · rintro ⟨u, b, e, z, hz⟩
    obtain ⟨w, c, d, y, hy, _⟩ := F.inter a b x z hz.symm
    exact ⟨w, c, e.trans d, y, hy⟩
  · rintro ⟨u, b, e, z, hz⟩
    exact ⟨u, a.trans b, e, z, by rw [← F.incl_trans a b, hz]⟩

/-- The exact fibre over an ideal, possibly empty. -/
abbrev Fibre (I : Set D) (r : D) := {x : X r // F.ideal r x = I}

/-- Equality witnessed by a common representative on a weaker condition. -/
def Same (x : X r) (y : X s) : Prop :=
  ∃ t, ∃ (a : r ≤ t) (b : s ≤ t) (z : X t), F.incl a z = x ∧ F.incl b z = y

theorem same_incl (a : r ≤ s) (x : X s) : F.Same (F.incl a x) x :=
  ⟨s, a, le_rfl, x, rfl, F.incl_refl x⟩

theorem same_refl (x : X r) : F.Same x x :=
  ⟨r, le_rfl, le_rfl, x, F.incl_refl x, F.incl_refl x⟩

variable {F} {x : X r} {y : X s} {z : X t}

theorem Same.symm (e : F.Same x y) : F.Same y x := by
  obtain ⟨_, a, b, w, hw, hw'⟩ := e
  exact ⟨_, b, a, w, hw', hw⟩

theorem Same.trans (e : F.Same x y) (e' : F.Same y z) : F.Same x z := by
  obtain ⟨_, a, b, w, hx, hy⟩ := e
  obtain ⟨_, c, d, v, hy', hz⟩ := e'
  obtain ⟨u, l, m, p, hw, hv⟩ := F.inter b c w v (hy.trans hy'.symm)
  refine ⟨u, a.trans l, d.trans m, p, ?_, ?_⟩
  · rw [← F.incl_trans a l, hw, hx]
  · rw [← F.incl_trans d m, hv, hz]

theorem Same.eq {y : X r} (e : F.Same x y) : x = y := by
  obtain ⟨_, _, _, _, hx, hy⟩ := e
  exact hx.symm.trans hy

theorem Same.ideal_eq (e : F.Same x y) : F.ideal r x = F.ideal s y := by
  obtain ⟨_, a, b, w, rfl, rfl⟩ := e
  exact (F.ideal_incl a w).trans (F.ideal_incl b w).symm

variable (F)

/-- Membership in the ideal is exactly the ability to represent the element
at that position. No comparability of the two positions is assumed. -/
theorem mem_ideal_iff (x : X r) : s ∈ F.ideal r x ↔ ∃ y : X s, F.Same x y := by
  constructor
  · rintro ⟨t, a, b, z, hz⟩
    exact ⟨_, t, a, b, z, hz, rfl⟩
  · rintro ⟨y, h⟩
    exact h.ideal_eq.symm ▸ F.self_mem y

theorem existsUnique_same (hs : s ∈ I) (x : F.Fibre I r) :
    ∃! y : F.Fibre I s, F.Same x.val y.val := by
  obtain ⟨y, h⟩ := (F.mem_ideal_iff x.val).mp (x.property.symm ▸ hs)
  refine ⟨⟨y, h.ideal_eq.symm.trans x.property⟩, h, ?_⟩
  exact fun _ hy => Subtype.ext (hy.symm.trans h).eq

/-- Canonical transport within an ideal. Existence is by representation
and uniqueness is by intersection. -/
noncomputable def transport (hr : r ∈ I) (hs : s ∈ I) : F.Fibre I r ≃ F.Fibre I s where
  toFun x := Classical.choose (F.existsUnique_same hs x)
  invFun y := Classical.choose (F.existsUnique_same hr y)
  left_inv x :=
    ((Classical.choose_spec (F.existsUnique_same hr _)).2 x
      (Classical.choose_spec (F.existsUnique_same hs x)).1.symm).symm
  right_inv y :=
    ((Classical.choose_spec (F.existsUnique_same hs _)).2 y
      (Classical.choose_spec (F.existsUnique_same hr y)).1.symm).symm

theorem same_transport (hr : r ∈ I) (hs : s ∈ I) (x : F.Fibre I r) :
    F.Same x.val (F.transport hr hs x).val :=
  (Classical.choose_spec (F.existsUnique_same hs x)).1

theorem transport_eq_iff (hr : r ∈ I) (hs : s ∈ I) (x : F.Fibre I r) (y : F.Fibre I s) :
    F.transport hr hs x = y ↔ F.Same x.val y.val :=
  ⟨fun e => e ▸ F.same_transport hr hs x,
   fun h => Subtype.ext ((F.same_transport hr hs x).symm.trans h).eq⟩

@[simp] theorem transport_refl (hr : r ∈ I) (x : F.Fibre I r) :
    F.transport hr hr x = x :=
  (F.transport_eq_iff hr hr x x).mpr (F.same_refl _)

@[simp] theorem transport_trans (hr : r ∈ I) (hs : s ∈ I) (ht : t ∈ I) (x : F.Fibre I r) :
    F.transport hs ht (F.transport hr hs x) = F.transport hr ht x :=
  (F.transport_eq_iff _ _ _ _).mpr ((F.same_transport hr hs x).symm.trans
    (F.same_transport hr ht x))

/-- On comparable positions the transport to the stronger one is inclusion. -/
theorem transport_incl (hr : r ∈ I) (hs : s ∈ I) (a : r ≤ s) (y : F.Fibre I s) :
    (F.transport hs hr y).val = F.incl a y.val :=
  ((F.same_transport hs hr y).symm.trans (F.same_incl a y.val).symm).eq

theorem incl_transport (hr : r ∈ I) (hs : s ∈ I) (a : r ≤ s) (x : F.Fibre I r) :
    F.incl a (F.transport hr hs x).val = x.val := by
  rw [← F.transport_incl hr hs, F.transport_trans, F.transport_refl]

/-- A representative at every position, with no distinguished base position.
The nonemptiness clause rules out a spurious element for the empty ideal. -/
abbrev CanonicalFibre (I : Set D) :=
  {p : ∀ r, r ∈ I → F.Fibre I r // I.Nonempty ∧
    ∀ r hr s hs, F.Same (p r hr).val (p s hs).val}

/-- Each local fibre identifies with the common set for that ideal. -/
noncomputable def toCanonical (hr : r ∈ I) : F.Fibre I r ≃ F.CanonicalFibre I where
  toFun x := ⟨fun _ hs => F.transport hr hs x, ⟨r, hr⟩,
    fun _ hs _ ht => (F.same_transport hr hs x).symm.trans (F.same_transport hr ht x)⟩
  invFun p := p.val r hr
  left_inv x := F.transport_refl hr x
  right_inv p := by
    apply Subtype.ext
    funext s hs
    exact (F.transport_eq_iff hr hs _ _).mpr (p.property.2 r hr s hs)

@[simp] theorem toCanonical_transport (hr : r ∈ I) (hs : s ∈ I) (x : F.Fibre I r) :
    F.toCanonical hs (F.transport hr hs x) = F.toCanonical hr x := by
  apply Subtype.ext
  funext t ht
  exact F.transport_trans hr hs ht x

theorem toCanonical_eq_iff (hr : r ∈ I) (hs : s ∈ I) (x : F.Fibre I r) (y : F.Fibre I s) :
    F.toCanonical hr x = F.toCanonical hs y ↔ F.Same x.val y.val := by
  rw [← F.toCanonical_transport hr hs, (F.toCanonical hs).injective.eq_iff,
    F.transport_eq_iff]

theorem ideal_top [OrderTop D] (x : X ⊤) : F.ideal ⊤ x = Set.univ :=
  Set.eq_univ_of_forall fun _ => F.ideal_lower x le_top (F.self_mem x)

/-- The largest ideal gives exactly the representations on the top condition. -/
noncomputable def topCanonical [OrderTop D] : X ⊤ ≃ F.CanonicalFibre Set.univ :=
  (show X ⊤ ≃ F.Fibre Set.univ ⊤ from
    ⟨fun x => ⟨x, F.ideal_top x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩).trans
    (F.toCanonical (Set.mem_univ _))

/-- Any inhabited common fibre comes from an actual element and a genuine ideal. -/
theorem canonical_ideal (p : F.CanonicalFibre I) :
    I.Nonempty ∧ IsLowerSet I ∧ DirectedOn (· ≤ ·) I := by
  obtain ⟨r, hr⟩ := p.property.1
  obtain ⟨x, hx⟩ := p.val r hr
  exact ⟨⟨r, hr⟩, hx ▸ F.ideal_lower x, hx ▸ F.ideal_directed x⟩

theorem canonical_realized (p : F.CanonicalFibre I) :
    ∃ r, ∃ x : X r, F.ideal r x = I := by
  obtain ⟨r, hr⟩ := p.property.1
  exact ⟨r, (p.val r hr).val, (p.val r hr).property⟩

/-- All representatives of a point at finitely many specified conditions
are images of the same representative at one common weakening. -/
theorem finite_weakening (p : F.CanonicalFibre I) {S : Set D} (finite : S.Finite)
    (inside : S ⊆ I) : ∃ t, ∃ ht : t ∈ I, ∀ r, ∀ hr : r ∈ S, ∃ a : r ≤ t,
      F.incl a (p.val t ht).val = (p.val r (inside hr)).val := by
  obtain ⟨ne, _, dir⟩ := F.canonical_ideal p
  have upper : ∃ t ∈ I, ∀ r ∈ S, r ≤ t := by
    clear p
    induction S, finite using Set.Finite.induction_on with
    | empty =>
      obtain ⟨t, ht⟩ := ne
      exact ⟨t, ht, by simp⟩
    | @insert r S _ _ ih =>
      obtain ⟨hr, hs⟩ := Set.insert_subset_iff.mp inside
      obtain ⟨s, h, all⟩ := ih hs
      obtain ⟨t, ht, a, b⟩ := dir r hr s h
      refine ⟨t, ht, ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact a
      · exact (all x hx).trans b
  obtain ⟨t, ht, all⟩ := upper
  refine ⟨t, ht, fun r hr => ⟨all r hr, ?_⟩⟩
  exact ((F.same_incl _ _).trans (p.property.2 t ht r (inside hr))).eq

section Restriction

variable (q : D) (join : ∀ {s t : D}, s ≤ q → t ≤ q → ∃ u, IsLUB ({s, t} : Set D) u)

/-- Pass to the smaller cone below a chosen condition. A conditional join
puts the common representative back inside that cone. -/
def restrictCompatible
    (compatible : ∀ {r s t : D}, r ≤ s → r ≤ t → s ≤ q → t ≤ q →
      ∃ u, IsLUB ({s, t} : Set D) u) : LocalSystem (Set.Iic q) (fun i => X i.val) where
  incl a := F.incl (show _ ≤ _ from a)
  inj a := F.inj a
  incl_refl x := F.incl_refl x
  incl_trans a b x := F.incl_trans a b x
  inter {r s t} a b x y h := by
    obtain ⟨w, c, d, z, ex, ey⟩ := F.inter (r := r.val) (s := s.val) (t := t.val) a b x y h
    obtain ⟨u, j⟩ := compatible (r := r.val) (s := s.val) (t := t.val) a b s.property t.property
    have least (v : D) (sv : s.val ≤ v) (tv : t.val ≤ v) : u ≤ v := by
      apply j.2
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact sv
      · exact (Set.mem_singleton_iff.mp hx).symm ▸ tv
    have su : s.val ≤ u := j.1 (by simp)
    have tu : t.val ≤ u := j.1 (by simp)
    have uw := least w c d
    exact ⟨⟨u, least q s.property t.property⟩, su, tu, F.incl uw z,
      (F.incl_trans su uw z).trans ex, (F.incl_trans tu uw z).trans ey⟩

/-- Simpler specialization when all the binary joins below the cut exist. -/
def restrict : LocalSystem (Set.Iic q) (fun i => X i.val) :=
  F.restrictCompatible q (fun _ _ a b => join a b)

variable (compatible : ∀ {r s t : D}, r ≤ s → r ≤ t → s ≤ q → t ≤ q →
  ∃ u, IsLUB ({s, t} : Set D) u)

@[simp] theorem restrictCompatible_incl {r s : Set.Iic q} (a : r ≤ s) (x : X s.val) :
    (F.restrictCompatible q compatible).incl a x = F.incl (r := r.val) (s := s.val) a x := rfl

@[simp] theorem restrictCompatible_descends_iff {r s : Set.Iic q} (x : X r.val) (a : r ≤ s) :
    (F.restrictCompatible q compatible).Descends x a ↔ F.Descends (s := s.val) x a := Iff.rfl

@[simp] theorem restrict_incl {r s : Set.Iic q} (a : r ≤ s) (x : X s.val) :
    (F.restrict q join).incl a x = F.incl (r := r.val) (s := s.val) a x := rfl

@[simp] theorem restrict_descends_iff {r s : Set.Iic q} (x : X r.val) (a : r ≤ s) :
    (F.restrict q join).Descends x a ↔ F.Descends (s := s.val) x a := Iff.rfl

end Restriction

end LocalSystem

namespace CofinalChain

variable {D : Type u} [PartialOrder D] {I : Set D}

/-- Countability is needed only in the part of the ideal above the start. -/
theorem of_countable_section (directed : DirectedOn (· ≤ ·) I)
    {r : D} (hr : r ∈ I) (small : {d | d ∈ I ∧ r ≤ d}.Countable) :
    ∃ c : CofinalChain I, c.seq 0 = r := by
  let U := {d | d ∈ I ∧ r ≤ d}
  obtain ⟨f, hf⟩ := small.exists_eq_range ⟨r, hr, le_rfl⟩
  have mem (n : ℕ) : f n ∈ U := by
    change f n ∈ {d | d ∈ I ∧ r ≤ d}
    rw [hf]
    exact ⟨n, rfl⟩
  have ex (i : ℕ) (x : I) : ∃ y : I, x.val ≤ y.val ∧ f i ≤ y.val := by
    obtain ⟨y, hy, a, b⟩ := directed x.val x.property (f i) (mem i).1
    exact ⟨⟨y, hy⟩, a, b⟩
  let p : ℕ → I := Nat.rec ⟨r, hr⟩ fun i x => Classical.choose (ex i x)
  refine ⟨⟨fun i => (p i).val, fun i => (p i).property,
    monotone_nat_of_le_succ ?_, ?_, small⟩, rfl⟩
  · exact fun i => (Classical.choose_spec (ex i (p i))).1
  · intro d hd
    obtain ⟨y, hy, a, b⟩ := directed d hd r hr
    have hy' : y ∈ {d | d ∈ I ∧ r ≤ d} := ⟨hy, b⟩
    rw [hf] at hy'
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨i + 1, a.trans (Classical.choose_spec (ex i (p i))).2⟩

/-- Recover the ideal from the countable sequence alone. -/
theorem recover (c : CofinalChain I) (lower : IsLowerSet I) :
    I = {d | ∃ j, d ≤ c.seq j} := by
  ext d
  exact ⟨c.cofinal d, fun ⟨j, h⟩ => lower h (c.seq_mem j)⟩

/-- The intersection of antitone supports is determined by any cofinal chain. -/
theorem iInter_eq {A : Type v} (c : CofinalChain I) (B : D → Set A) (h : Antitone B) :
    (⋂ r ∈ I, B r) = ⋂ j, B (c.seq j) := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · exact fun h' j => h' _ (c.seq_mem j)
  · intro h' d hd
    obtain ⟨j, hj⟩ := c.cofinal d hd
    exact h hj (h' j)

omit [PartialOrder D] in
/-- A minimum of the sum of levels exists for every nonempty set of conditions. -/
theorem minimum (hne : I.Nonempty) (h m : D → ℕ) :
    ∃ r ∈ I, ∀ d ∈ I, h r + m r ≤ h d + m d := by
  classical
  have ex : ∃ n : ℕ, ∃ d ∈ I, h d + m d = n := by
    obtain ⟨d, hd⟩ := hne
    exact ⟨_, d, hd, rfl⟩
  obtain ⟨r, hr, e⟩ := Nat.find_spec ex
  exact ⟨r, hr, fun d hd => e.le.trans (Nat.find_min' ex ⟨d, hd, rfl⟩)⟩

/-- Neither level can change in the part above a minimum of the sum. -/
theorem constant_above {r : D} {h m : D → ℕ} (hh : Antitone h) (hm : Antitone m)
    (least : ∀ d ∈ I, h r + m r ≤ h d + m d) {s : D} (hs : s ∈ I) (a : r ≤ s) :
    h s = h r ∧ m s = m r := by
  have h₁ := hh a
  have h₂ := hm a
  have h₃ := least s hs
  omega

/-- Choose a starting position of minimum total level. The only remaining
geometric input is countability of sections with both levels constant. -/
theorem of_levels (hne : I.Nonempty) (directed : DirectedOn (· ≤ ·) I)
    {h m : D → ℕ} (hh : Antitone h) (hm : Antitone m)
    (small : ∀ r ∈ I, (∀ s ∈ I, r ≤ s → h s = h r ∧ m s = m r) →
      {s | s ∈ I ∧ r ≤ s}.Countable) :
    ∃ c : CofinalChain I, (∀ d ∈ I, h (c.seq 0) + m (c.seq 0) ≤ h d + m d) ∧
      ∀ j, h (c.seq j) = h (c.seq 0) ∧ m (c.seq j) = m (c.seq 0) := by
  obtain ⟨r, hr, least⟩ := minimum hne h m
  have const : ∀ s ∈ I, r ≤ s → h s = h r ∧ m s = m r :=
    fun _ hs a => constant_above hh hm least hs a
  obtain ⟨c, hc⟩ := of_countable_section directed hr (small r hr const)
  refine ⟨c, hc.symm ▸ least, fun j => ?_⟩
  exact constant_above hh hm (hc.symm ▸ least) (c.seq_mem j) (c.mono (Nat.zero_le _))

end CofinalChain

end Halving
