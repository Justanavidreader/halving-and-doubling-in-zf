/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7, (7).
Two names and their common marker readings are recorded modulo simultaneous rotation. -/

import Halving.CodesReduction
import Halving.SupportExceptional

/-!
# Recording simultaneous rotations

A local record is the orbit of two names and the marker readings on their
joint exceptional set. It is essential that all three entries of a record
are moved by the same rotation. The marker readings elsewhere are discarded.
All names and the object on which a rotation acts here are in the ambient
presentation.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

universe u v

variable {I : Type u} {h : I → ℕ} {m : ℕ} {W E : Set I}
variable {N : Type v} [AddAction (Rotation h) N]

theorem On.mono {g : Rotation h} (hg : On E g) (he : E ⊆ W) : On W g :=
  fun _ hi => hg _ (fun h' => hi (he h'))

theorem On.add {g k : Rotation h} (hg : On E g) (hk : On E k) : On E (g + k) := by
  intro i hi
  simp [hg i hi, hk i hi]

theorem On.sub {g k : Rotation h} (hg : On E g) (hk : On E k) : On E (g - k) := by
  intro i hi
  simp [hg i hi, hk i hi]

theorem on_restrict (E : Set I) (g : Rotation h) : On E (restrict E g) :=
  fun _ hi => restrict_notMem _ hi

/-- The subgroup on a countable exceptional set is countable, regardless
of the size of the ambient direct sum. -/
theorem countable_rotations (h : I → ℕ) (hc : E.Countable) :
    Countable {g : Rotation h // On E g} := by
  classical
  let := hc.to_subtype
  let f (g : {g : Rotation h // On E g}) : Rotation (fun i : E => h i) :=
    DFinsupp.subtypeDomain (· ∈ E) g.val
  apply Function.Injective.countable (f := f)
  intro a b he
  apply Subtype.ext
  refine DFinsupp.ext fun i => ?_
  by_cases hi : i ∈ E
  · exact congrArg (fun g => g (⟨i,hi⟩ : E)) he
  · rw [a.property i hi, b.property i hi]

/-- The full vector is only used as input to the encoding. -/
abbrev Vector (h : I → ℕ) (m : ℕ) := ∀ i, C (min (h i) m)

/-- A record lives on an explicitly indicated set. Its marker component
has entries only on that set. -/
abbrev LocalCode (h : I → ℕ) (m : ℕ) (N : Type v) :=
  Σ E : Set I, Set (N × N × ((i : E) → C (min (h i) m)))

/-- The common exceptional set of a pair. -/
def sites (h : I → ℕ) (W : Set I) [AddAction (Rotation h) N] (a b : N) :=
  exceptional h W a ∪ exceptional h W b

theorem sites_subset (h : I → ℕ) (W : Set I) [AddAction (Rotation h) N] (a b : N) :
    sites h W a b ⊆ W :=
  Set.union_subset (exceptional_subset _ _ _) (exceptional_subset _ _ _)

theorem sites_vadd (W : Set I) (g : Rotation h) (a b : N) :
    sites h W (g +ᵥ a) (g +ᵥ b) = sites h W a b := by
  simp only [sites, exceptional_vadd]

/-- A rotation acts on the marker by coordinatewise reduction. -/
def readings (E : Set I) (z : Vector h m) (g : Rotation h) (i : E) :
    C (min (h i) m) :=
  z i + reduce (h i) m (g i)

/-- Encoding with an explicit index set. -/
def packet (E : Set I) (a b : N) (z : Vector h m) : LocalCode h m N :=
  ⟨E, Set.range (fun g : {g : Rotation h // On E g} =>
    (g.val +ᵥ a, g.val +ᵥ b, readings E z g.val))⟩

def record (W : Set I) (a b : N) (z : Vector h m) : LocalCode h m N :=
  packet (sites h W a b) a b z

/-- Both the domain of the reading and the set of triples are countable. -/
theorem record_countable {a b : N} (z : Vector h m)
    (ha : (exceptional h W a).Countable) (hb : (exceptional h W b).Countable) :
    (record W a b z).1.Countable ∧ (record W a b z).2.Countable := by
  have hc : (sites h W a b).Countable := ha.union hb
  let := countable_rotations h hc
  exact ⟨hc, Set.countable_range _⟩

/-- Translating two names and the marker by the same element of the
exceptional subgroup does not change the recorded orbit. -/
theorem packet_shift {a b : N} {z z' : Vector h m} {g : Rotation h}
    (hg : On E g) (hz : ∀ i ∈ E, z' i = z i + reduce (h i) m (g i)) :
    packet E (g +ᵥ a) (g +ᵥ b) z' = packet E a b z := by
  have shifted (k : Rotation h) :
      readings E z' k = readings E z (k + g) := by
    funext i
    dsimp only [readings]
    rw [hz _ i.property, DFinsupp.add_apply, map_add, add_assoc, add_comm (reduce _ _ (g _))]
  apply congrArg (Sigma.mk E)
  apply Set.Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨k.val + g, On.add k.property hg⟩, ?_⟩
    simp only [add_vadd, shifted]
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨k.val - g, On.sub k.property hg⟩, ?_⟩
    simp only [← add_vadd, shifted, sub_add_cancel]

/-- A transport can use a rotation on the full local diagram. Dropping its
other coordinates leaves both names, and all recorded readings, unchanged. -/
theorem record_shift {a b : N} {z z' : Vector h m} {g : Rotation h}
    (hg : On W g) (hz : ∀ i ∈ W, z' i = z i + reduce (h i) m (g i)) :
    record W (g +ᵥ a) (g +ᵥ b) z' = record W a b z := by
  let F := sites h W a b
  have hf : F ⊆ W := sites_subset _ _ _ _
  have hg' : On W (restrict F g) := (on_restrict _ _).mono hf
  have ha : restrict F g +ᵥ a = g +ᵥ a :=
    vadd_eq_of_agree hg' hg (fun _ hi => restrict_mem _ (Or.inl hi : _ ∈ F))
  have hb : restrict F g +ᵥ b = g +ᵥ b :=
    vadd_eq_of_agree hg' hg (fun _ hi => restrict_mem _ (Or.inr hi : _ ∈ F))
  unfold record
  rw [sites_vadd, ← ha, ← hb]
  apply packet_shift (on_restrict F g)
  intro i hi
  rw [restrict_mem _ hi, hz i (hf hi)]

/-- Equal packets on a common diagram admit one simultaneous rotation whose
reduction vanishes on all its allowed coordinates. -/
theorem common_packet {a b a' b' : N} {z z' : Vector h m}
    (eq : packet E a b z = packet E a' b' z')
    (same : ∀ i ∈ E, z i = z' i) :
    ∃ g : Rotation h, On E g ∧ (∀ i ∈ E, reduce (h i) m (g i) = 0) ∧
      g +ᵥ a = a' ∧ g +ᵥ b = b' := by
  have rhs : (a', b', fun i : E => z' i) ∈ (packet E a' b' z').2 := by
    refine ⟨⟨0, fun _ _ => rfl⟩, ?_⟩
    simp
    funext i
    simp [readings]
  have sets : (packet E a b z).2 = (packet E a' b' z').2 :=
    eq_of_heq (Sigma.mk.inj eq).2
  rw [← sets] at rhs
  obtain ⟨g, hg⟩ := rhs
  obtain ⟨ga, gb, gz⟩ := Prod.mk.inj hg |>.imp_right Prod.mk.inj
  refine ⟨g.val, g.property, ?_, ga, gb⟩
  intro i hi
  have hz : z i + reduce (h i) m (g.val i) = z' i := congrFun gz ⟨i,hi⟩
  rw [← same i hi] at hz
  exact add_left_cancel (hz.trans (add_zero _).symm)

/-- Equal records with equal local readings give one simultaneous multiple of
`2^m`. The exceptional sets are recovered from the record before cancellation. -/
theorem common_record {a b a' b' : N} {z z' : Vector h m}
    (eq : record W a b z = record W a' b' z')
    (same : ∀ i ∈ W, z i = z' i) :
    ∃ y : Rotation h, On W y ∧ ((2 ^ m : ℕ) • y) +ᵥ a = a' ∧
      ((2 ^ m : ℕ) • y) +ᵥ b = b' := by
  have hf := sites_subset h W a b
  have hs : sites h W a b = sites h W a' b' := (Sigma.mk.inj eq).1
  unfold record at eq
  rw [← hs] at eq
  obtain ⟨g, hg, hz, ga, gb⟩ := common_packet eq (fun i hi => same i (hf hi))
  obtain ⟨y, hy, rfl⟩ := (kernel_iff hg).mp hz
  exact ⟨y, hy.mono hf, ga, gb⟩

end Halving.Codes
