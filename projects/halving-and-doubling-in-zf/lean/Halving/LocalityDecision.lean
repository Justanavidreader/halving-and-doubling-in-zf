/- Paper reference: Halving-and-doubling.latex, §3.2, Lemma 3.
A local assertion witnessed below a diagram is witnessed by the restricted data there. -/

import Halving.LocalityGeometry

/-!
# Decisions at a local support

Stronger conditions are smaller. A witness at `(d,s)` for a local assertion
at `r` already gives a witness at `(d ↾ r, r)`. We work directly with
the product forcing, making the step from an arbitrary first filter to
one meeting the appropriate dense set explicit.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type}
  [Group Γ] [PartialOrder D]

/-- Regular forcing predicate invariant under the indicated subgroup. -/
structure Stable {P : Type u} [PartialOrder P] (S : SymmetricSystem.{u} P Γ)
    (K : Subgroup Γ) (T : P → Prop) : Prop where
  mono : ∀ {p q}, q ≤ p → T p → T q
  dense : ∀ p, (∀ q, q ≤ p → ∃ w, w ≤ q ∧ T w) → T p
  inv : ∀ g ∈ K, ∀ p, T p ↔ T (S.move g p)

/-- Forcing negation. -/
def refutes {P : Type u} [PartialOrder P] (T : P → Prop) (p : P) :=
  ∀ q, q ≤ p → ¬ T q

theorem Stable.neg {P : Type u} [PartialOrder P] {S : SymmetricSystem.{u} P Γ}
    {K : Subgroup Γ} {T : P → Prop} (hT : Stable S K T) :
    Stable S K (refutes T) := by
  refine ⟨fun h h' q hq => h' q (hq.trans h), ?_, ?_⟩
  · intro p h q hq ht
    obtain ⟨w,hw,hn⟩ := h q hq
    exact hn w le_rfl (hT.mono hw ht)
  · intro g hg p
    constructor
    · intro h q hq ht
      obtain ⟨q,rfl⟩ := (S.move g).surjective q
      exact h q ((S.move g).le_iff_le.mp hq) ((hT.inv g hg q).mpr ht)
    · intro h q hq ht
      exact h _ ((S.move g).monotone hq) ((hT.inv g hg q).mp ht)

/-- Witnessed by a condition in the first filter. -/
def First (F : GenericFilter (Data Val)) (r : D) (T : Data Val × D → Prop) : Prop :=
  ∃ d : Data Val, d ∈ F ∧ T (d,r)

abbrev EqFirst (S : SymmetricSystem.{u} (Data Val × D) Γ)
    (F : GenericFilter (Data Val)) (r : D) (σ τ : S.Name) :=
  First F r (fun p => S.atomic.EqF p σ τ)

abbrev MemFirst (S : SymmetricSystem.{u} (Data Val × D) Γ)
    (F : GenericFilter (Data Val)) (r : D) (σ τ : S.Name) :=
  First F r (fun p => S.atomic.MemF p σ τ)

variable {S : SymmetricSystem.{u} (Data Val × D) Γ}
  {F : GenericFilter (Data Val)}

theorem eqFirst_equiv (S : SymmetricSystem.{u} (Data Val × D) Γ)
    (F : GenericFilter (Data Val)) (r : D) : Equivalence (EqFirst S F r) := by
  constructor
  · intro σ
    obtain ⟨d,hd⟩ := F.nonempty
    exact ⟨d,hd,S.atomic.eq_refl _ _⟩
  · rintro σ τ ⟨d,hd,he⟩
    exact ⟨d,hd,S.atomic.eq_symm he⟩
  · rintro σ τ υ ⟨d,hd,he⟩ ⟨e,hem,he'⟩
    obtain ⟨a,ha,had,hae⟩ := F.directed _ hd _ hem
    exact ⟨a,ha,S.atomic.eq_trans (S.atomic.eq_mono (show ((OrderDual.ofDual a : Data Val),r) ≤ (d,r) from ⟨had,le_rfl⟩) he)
      (S.atomic.eq_mono (show ((OrderDual.ofDual a : Data Val),r) ≤ (e,r) from ⟨hae,le_rfl⟩) he')⟩

theorem memFirst_of_eq {r : D} {σ τ X : S.Name} (h : EqFirst S F r σ τ)
    (hm : MemFirst S F r τ X) : MemFirst S F r σ X := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,hem,hm⟩ := hm
  obtain ⟨a,ha,had,hae⟩ := F.directed _ hd _ hem
  exact ⟨a,ha,(S.atomic.mem_congr (S.atomic.eq_mono (show ((OrderDual.ofDual a : Data Val),r) ≤ (d,r) from ⟨had,le_rfl⟩) he)
    (S.atomic.eq_refl _ X)).mpr (S.atomic.mem_mono (show ((OrderDual.ofDual a : Data Val),r) ≤ (e,r) from ⟨hae,le_rfl⟩) hm)⟩

namespace Geometry

variable (G : Geometry S L) {r s : D} {d : Data Val} {T : Data Val × D → Prop}

theorem cut_root {k : Γ} (hk : k ∈ G.root r) (d : Data Val) :
    G.restrict (G.onR k d) r = G.restrict d r := by
  have e : G.motion.perm k '' G.labels r = G.labels r := by
    rw [← G.labels_move,G.fixedD hk]
  have h := G.cut_move k (G.labels r) d
  rw [e,G.fixedR hk] at h
  exact h

/-- Move both diagram and data jointly off a specified countercondition.
No compatibility of the original pair off the root is used. -/
theorem fresh_compatible (hs : s ≤ r) {p : Data Val × D} (hp : p ≤ G.trigger d r) :
    ∃ k ∈ G.root r, G.labels (G.onD k s) ∩ G.used p ⊆ G.labels r ∧
      Compatible p (S.move k (d,s)) := by
  obtain ⟨k,hk,hfresh⟩ := G.motion.fresh
    ((G.anti hs).trans (Set.subset_union_left : G.labels s ⊆ G.used (d,s)))
    (G.used_small (d,s)) (G.used_small p)
  have hkD : G.onD k s ≤ r := ((G.onD k).monotone hs).trans_eq (G.fixedD hk)
  have overlap : G.labels (G.onD k s) ∩ G.used p ⊆ G.labels r := by
    rw [G.labels_move]
    exact fun _ hx => hfresh ⟨Set.image_mono Set.subset_union_left hx.1,hx.2⟩
  have bothD : Meets G.labels r p.2 (G.onD k s) :=
    ⟨hp.2,hkD,fun _ hx => overlap ⟨hx.2,Or.inl hx.1⟩⟩
  obtain ⟨w,hwp,hwk⟩ := G.amalgamate_two bothD
  have data : foot G.endpts p.1 ∩ foot G.endpts (G.onR k d) ⊆ G.labels r := by
    rw [G.foot_move]
    exact fun _ hx => hfresh ⟨Set.image_mono Set.subset_union_right hx.2,Or.inr hx.1⟩
  obtain ⟨b,hbp,hbk⟩ := compatible_of_cut data (hp.1.trans_eq (G.cut_root hk d).symm)
  refine ⟨k,hk,overlap,?_⟩
  rw [G.move]
  exact ⟨(b,w),⟨hbp,hwp⟩,⟨hbk,hwk⟩⟩

/-- Product form of the decision lemma. -/
theorem decision (hT : Stable S (G.root r) T) (hs : s ≤ r) (ht : T (d,s)) :
    T (G.trigger d r) := by
  apply hT.dense
  intro p hp
  obtain ⟨k,hk,_,q,hq,hqk⟩ := G.fresh_compatible hs hp
  exact ⟨q,hq,hT.mono hqk ((hT.inv k hk _).mp ht)⟩

/-- Equality and membership are the actual recursive atomic predicates. -/
theorem stable_eq {σ τ : S.Name} (hσ : G.Local r σ) (hτ : G.Local r τ) :
    Stable S (G.root r) (fun p => S.atomic.EqF p σ τ) := by
  refine ⟨S.atomic.eq_mono, fun p => S.atomic_regular.1 p σ τ, ?_⟩
  intro g hg p
  simpa only [hσ g hg,hτ g hg] using S.eq_symmetry g p σ τ

theorem stable_mem {σ τ : S.Name} (hσ : G.Local r σ) (hτ : G.Local r τ) :
    Stable S (G.root r) (fun p => S.atomic.MemF p σ τ) := by
  refine ⟨S.atomic.mem_mono, fun p => S.atomic_regular.2 p σ τ, ?_⟩
  intro g hg p
  simpa only [hσ g hg,hτ g hg] using S.mem_symmetry g p σ τ

/-- Full formula forcing over the HS class is covered as well. -/
theorem stable_formula {n : ℕ} (φ : Formula n) {v : Fin n → S.Name}
    (hv : ∀ i, G.Local r (v i)) :
    Stable S (G.root r) (fun p => S.Forces v p φ) := by
  refine ⟨S.atomic.forceFormula_mono, fun _ => S.atomic.forceFormula_of_dense S.atomic_regular, ?_⟩
  intro g hg p
  have e : (fun i => g • v i) = v := funext fun i => hv i g hg
  simpa only [e] using S.forces_symmetry g φ v p

theorem first_iff (hT : Stable S (G.root r) T) (hs : s ≤ r) :
    First F s T ↔ First F r T := by
  constructor
  · rintro ⟨e,he,ht⟩
    exact ⟨e,he,hT.mono (show (e,r) ≤ G.trigger e r from ⟨le_cut _ _ _,le_rfl⟩)
      (G.decision hT hs ht)⟩
  · rintro ⟨e,he,ht⟩
    exact ⟨e,he,hT.mono (show (e,s) ≤ (e,r) from ⟨le_rfl,hs⟩) ht⟩

/-- Information retained in the first filter on the root's labels. -/
def trace (F : GenericFilter (Data Val)) (r : D) : Set (Data Val) :=
  {e | ∃ d : Data Val, d ∈ F ∧ G.restrict d r = e}

theorem first_iff_trace (hT : Stable S (G.root r) T) (hs : s ≤ r) :
    First F s T ↔ ∃ e ∈ G.trace F r, T (e,r) := by
  constructor
  · rintro ⟨e,he,ht⟩
    exact ⟨_,⟨e,he,rfl⟩,G.decision hT hs ht⟩
  · rintro ⟨_,⟨e,he,rfl⟩,ht⟩
    exact ⟨e,he,hT.mono (show (e,s) ≤ G.trigger e r from ⟨le_cut _ _ _,hs⟩) ht⟩

theorem trace_congr {F' : GenericFilter (Data Val)}
    (hT : Stable S (G.root r) T) (h : G.trace F r = G.trace F' r) :
    First F r T ↔ First F' r T := by
  rw [G.first_iff_trace hT le_rfl,G.first_iff_trace hT le_rfl,h]

/-- Conditions in the first forcing whose root restrictions already decide. -/
def deciding (r : D) (T : Data Val × D → Prop) : Set (Data Val) :=
  {d | T (G.trigger d r) ∨ refutes T (G.trigger d r)}

theorem dense_deciding (hT : Stable S (G.root r) T) :
    Dense (G.deciding r T) := by
  intro e
  by_cases h : ∃ p, p ≤ (e,r) ∧ T p
  · obtain ⟨⟨a,s⟩,ha,ht⟩ := h
    exact ⟨a,ha.1,Or.inl (G.decision hT ha.2 ht)⟩
  · have hn : refutes T (e,r) := fun q hq ht => h ⟨q,hq,ht⟩
    exact ⟨e,le_rfl,Or.inr (G.decision hT.neg le_rfl hn)⟩

/-- A first filter meeting this dense set gives exactly one answer at r. -/
theorem decides (hT : Stable S (G.root r) T)
    (hF : ∃ d : Data Val, d ∈ F ∧ d ∈ G.deciding r T) :
    First F r T ↔ ¬ First F r (refutes T) := by
  constructor
  · rintro ⟨d,hd,ht⟩ ⟨e,he,hn⟩
    obtain ⟨a,had,hae⟩ := compatible_of_mem F hd he
    exact hn (a,r) ⟨hae,le_rfl⟩ (hT.mono (show ((OrderDual.ofDual a : Data Val),r) ≤ (d,r) from ⟨had,le_rfl⟩) ht)
  · intro hn
    obtain ⟨d,hd,h⟩ := hF
    have le : (d,r) ≤ G.trigger d r := ⟨le_cut _ _ _,le_rfl⟩
    exact h.elim (fun ht => ⟨d,hd,hT.mono le ht⟩)
      fun hneg => (hn ⟨d,hd,hT.neg.mono le hneg⟩).elim

end Geometry

end

end Halving.Locality
