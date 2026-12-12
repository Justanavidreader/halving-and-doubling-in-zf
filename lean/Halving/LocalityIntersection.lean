/- Paper reference: Halving-and-doubling.latex, §3.2, Lemma 4.
A fresh third copy and mixing produce a common local representative without increasing
rank. -/

import Halving.LocalityDecision

/-!
# Intersection by moving copies

Two activated translates are compared first when their diagrams are
disjoint away from the root. Both placements are extended over a common
fresh copy of the second name's support. Pairwise overlaps are checked
before amalgamating the three diagrams and the three partial assignments.
A third fresh translate reduces the arbitrary case to the separated one.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient Cardinal

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

namespace Geometry

variable (G : Geometry S L) {r s t v : D} {d : Data Val}
  {a b l k : Γ} {p : Data Val × D}

theorem extends_root (hs : s ≤ r) (ha : a ∈ G.root r) :
    G.onD a s ≤ r := ((G.onD a).monotone hs).trans_eq (G.fixedD ha)

theorem extends_copy (hvs : v ≤ s) (hk : a⁻¹ * k ∈ G.root s) :
    G.onD k v ≤ G.onD a s := ((G.onD k).monotone hvs).trans_eq (G.agreeD hk)

/-- The fresh t-copy avoids the countercondition, so the prescribed
motions are compatible on the original overlap. -/
theorem extend_pair (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (ha : a ∈ G.root r) (hl : l ∈ G.root r)
    (hs : p.2 ≤ G.onD a s) (ht : G.labels (G.onD l t) ∩ G.used p ⊆ G.labels r)
    {Y : Set L} (hy : #Y ≤ ℵ₁) :
    ∃ k : Γ, a⁻¹ * k ∈ G.root s ∧ l⁻¹ * k ∈ G.root t ∧
      G.labels (G.onD k v) ∩ Y ⊆ G.labels (G.onD a s) ∪ G.labels (G.onD l t) := by
  have ov : G.labels (G.onD a s) ∩ G.labels (G.onD l t) ⊆ G.labels r :=
    fun _ hx => ht ⟨hx.2,Or.inl (G.anti hs hx.1)⟩
  simp only [G.labels_move] at ov ⊢
  exact G.motion.place (G.anti h.left) (G.anti h.right) (G.anti hvs) (G.anti hvt)
    (G.small v) hy h.overlap ha hl ov

theorem overlap_used (hs : s ≤ r) (ha : a ∈ G.root r)
    (ht : G.labels (G.onD l t) ∩ G.used p ⊆ G.labels r)
    {Y : Set L} (hy : G.used p ⊆ Y)
    (hk : G.labels (G.onD k v) ∩ Y ⊆ G.labels (G.onD a s) ∪ G.labels (G.onD l t)) :
    G.labels (G.onD k v) ∩ G.used p ⊆ G.labels (G.onD a s) := by
  rintro x ⟨hx,hp⟩
  exact (hk ⟨hx,hy hp⟩).elim id fun hlt =>
    G.anti (G.extends_root hs ha) (ht ⟨hlt,hp⟩)

/-- When data lie on v, the transported data lie on its copy too. -/
theorem foot_copy (hd : foot G.endpts d ⊆ G.labels v) (k : Γ) :
    foot G.endpts (G.onR k d) ⊆ G.labels (G.onD k v) := by
  rw [G.foot_move,G.labels_move]
  exact Set.image_mono hd

/-- A copy extending a prescribed motion has exactly the prescribed
data on the corresponding overlap. -/
theorem restrict_copy (hk : a⁻¹ * k ∈ G.root s) (d : Data Val) :
    G.restrict (G.onR k d) (G.onD a s) = G.onR a (G.restrict d s) := by
  rw [← G.agreeD hk]
  unfold restrict
  rw [G.labels_move,G.cut_move]
  exact G.agreeR hk d

theorem compatible_copy (hd : foot G.endpts d ⊆ G.labels v)
    (hk : a⁻¹ * k ∈ G.root s)
    (hp : p.1 ≤ G.onR a (G.restrict d s))
    (ov : G.labels (G.onD k v) ∩ G.used p ⊆ G.labels (G.onD a s)) :
    Compatible p.1 (G.onR k d) := by
  apply compatible_of_cut (endpts := G.endpts) (X := G.labels (G.onD a s))
  · exact fun _ hx => ov ⟨G.foot_copy hd k hx.2, Or.inr hx.1⟩
  · exact hp.trans_eq (G.restrict_copy hk d).symm

theorem compatible_shared {k₀ k₁ : Γ} (hd : foot G.endpts d ⊆ G.labels v)
    (h₀ : l⁻¹ * k₀ ∈ G.root t) (h₁ : l⁻¹ * k₁ ∈ G.root t)
    (ov : G.labels (G.onD k₀ v) ∩ G.labels (G.onD k₁ v) ⊆ G.labels (G.onD l t)) :
    Compatible (G.onR k₀ d) (G.onR k₁ d) := by
  apply compatible_of_cut (endpts := G.endpts) (X := G.labels (G.onD l t))
  · exact fun _ hx => ov ⟨G.foot_copy hd k₀ hx.1, G.foot_copy hd k₁ hx.2⟩
  · exact (le_cut _ _ _).trans_eq ((G.restrict_copy h₀ d).trans (G.restrict_copy h₁ d).symm)

/-- The geometric core. Two separated activated copies of s extend to
copies of v with the *same* prescribed motion on t. The resulting
conditions have a joint strengthening below the given p. -/
theorem common_extension (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hd : foot G.endpts d ⊆ G.labels v)
    (ha : a ∈ G.root r) (hb : b ∈ G.root r)
    (sep : G.labels (G.onD a s) ∩ G.labels (G.onD b s) ⊆ G.labels r)
    (pa : p ≤ S.move a (G.trigger d s)) (pb : p ≤ S.move b (G.trigger d s)) :
    ∃ l k₀ k₁ : Γ, a⁻¹ * k₀ ∈ G.root s ∧ b⁻¹ * k₁ ∈ G.root s ∧
      l⁻¹ * k₀ ∈ G.root t ∧ l⁻¹ * k₁ ∈ G.root t ∧
      ∃ q, q ≤ p ∧ q ≤ S.move k₀ (d,v) ∧ q ≤ S.move k₁ (d,v) := by
  rw [trigger,G.move] at pa pb
  obtain ⟨l,hl,fresh⟩ := G.motion.fresh (G.anti h.right) (G.small t) (G.used_small p)
  rw [← G.labels_move] at fresh
  obtain ⟨k₀,h₀s,h₀t,h₀⟩ := G.extend_pair h hvs hvt ha hl pa.2 fresh (G.used_small p)
  obtain ⟨k₁,h₁s,h₁t,h₁⟩ := G.extend_pair h hvs hvt hb hl pb.2 fresh
    (small_union (G.used_small p) (G.small (G.onD k₀ v)))
  have ov₀ := G.overlap_used h.left ha fresh Set.Subset.rfl h₀
  have ov₁ := G.overlap_used h.left hb fresh Set.subset_union_left h₁
  have shared : G.labels (G.onD k₀ v) ∩ G.labels (G.onD k₁ v) ⊆
      G.labels (G.onD l t) := by
    rintro x ⟨hx,hy⟩
    rcases h₁ ⟨hy,Or.inr hx⟩ with hs | ht
    · have hx' := ov₀ ⟨hx,Or.inl (G.anti pb.2 hs)⟩
      exact G.anti (G.extends_root h.right hl) (sep ⟨hx',hs⟩)
    · exact ht
  have m₀ : Meets G.labels (G.onD a s) p.2 (G.onD k₀ v) :=
    ⟨pa.2,G.extends_copy hvs h₀s,fun _ hx => ov₀ ⟨hx.2,Or.inl hx.1⟩⟩
  have m₁ : Meets G.labels (G.onD b s) p.2 (G.onD k₁ v) :=
    ⟨pb.2,G.extends_copy hvs h₁s,fun _ hx => ov₁ ⟨hx.2,Or.inl hx.1⟩⟩
  have mt : Meets G.labels (G.onD l t) (G.onD k₀ v) (G.onD k₁ v) :=
    ⟨G.extends_copy hvt h₀t,G.extends_copy hvt h₁t,shared⟩
  obtain ⟨w,hwp,hw₀,hw₁⟩ := G.amalgamate m₀ m₁ mt
  obtain ⟨e,hep,he₀,he₁⟩ := amalgamate_data
    (G.compatible_copy hd h₀s pa.1 ov₀) (G.compatible_copy hd h₁s pb.1 ov₁)
    (G.compatible_shared hd h₀t h₁t shared)
  refine ⟨l,k₀,k₁,h₀s,h₁s,h₀t,h₁t,(e,w),⟨hep,hwp⟩,?_⟩
  rw [G.move,G.move]
  exact ⟨⟨he₀,hw₀⟩,⟨he₁,hw₁⟩⟩

variable {σ τ : S.Name}

/-- Compare the two copies by transporting both equalities to the
same translate of τ. Literal equality of the transported names uses
the prescribed rotations as well as agreement of permutations. -/
theorem separated_eq (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hd : foot G.endpts d ⊆ G.labels v) (hσ : G.Local s σ) (hτ : G.Local t τ)
    (he : S.atomic.EqF (d,v) σ τ) (ha : a ∈ G.root r) (hb : b ∈ G.root r)
    (sep : G.labels (G.onD a s) ∩ G.labels (G.onD b s) ⊆ G.labels r)
    (pa : p ≤ S.move a (G.trigger d s)) (pb : p ≤ S.move b (G.trigger d s)) :
    S.atomic.EqF p (a • σ) (b • σ) := by
  apply S.atomic_regular.1
  intro q hq
  obtain ⟨l,k₀,k₁,h₀s,h₁s,h₀t,h₁t,w,hw,hw₀,hw₁⟩ :=
    G.common_extension h hvs hvt hd ha hb sep (hq.trans pa) (hq.trans pb)
  have e₀ := S.atomic.eq_mono hw₀ ((S.eq_symmetry k₀ (d,v) σ τ).mp he)
  have e₁ := S.atomic.eq_mono hw₁ ((S.eq_symmetry k₁ (d,v) σ τ).mp he)
  rw [G.agreeName hσ h₀s,G.agreeName hτ h₀t] at e₀
  rw [G.agreeName hσ h₁s,G.agreeName hτ h₁t] at e₁
  exact ⟨w,hw,S.atomic.eq_trans e₀ (S.atomic.eq_symm e₁)⟩

theorem trigger_le (hs : s ≤ r) (d : Data Val) :
    G.trigger d s ≤ G.trigger d r :=
  ⟨(le_cut _ _ _).trans_eq (cut_cut G.endpts (G.anti hs) d),hs⟩

theorem trigger_fixed (ha : a ∈ G.root r) (d : Data Val) :
    S.move a (G.trigger d r) = G.trigger d r := by
  unfold trigger restrict
  rw [G.move,G.fixedD ha,G.fixedR ha]

/-- Arbitrary overlaps reduce to two separated pairs by adjoining a
third translate fresh for the whole proposed countercondition. -/
theorem coherent (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hd : foot G.endpts d ⊆ G.labels v) (hσ : G.Local s σ) (hτ : G.Local t τ)
    (he : S.atomic.EqF (d,v) σ τ) :
    Coherent (G.root r) σ (G.trigger d s) := by
  intro a ha b hb p pa pb
  apply S.atomic_regular.1
  intro q hq
  have qa := hq.trans pa
  have qb := hq.trans pb
  have qr : q ≤ G.trigger (G.restrict d s) r := by
    have hqr := qa.trans ((S.move a).monotone (G.trigger_le h.left d))
    rw [G.trigger_fixed ha] at hqr
    unfold trigger restrict
    rw [cut_cut G.endpts (G.anti h.left)]
    exact hqr
  obtain ⟨k,hk,hfresh,w,hw,hwk⟩ := G.fresh_compatible h.left qr
  have sep (g : Γ) (h : q ≤ S.move g (G.trigger d s)) :
      G.labels (G.onD g s) ∩ G.labels (G.onD k s) ⊆ G.labels r := by
    rw [trigger,G.move] at h
    exact fun _ hx => hfresh ⟨hx.2,Or.inl (G.anti h.2 hx.1)⟩
  have ea := G.separated_eq h hvs hvt hd hσ hτ he ha hk (sep a qa) (hw.trans qa) hwk
  have eb := G.separated_eq h hvs hvt hd hσ hτ he hb hk (sep b qb) (hw.trans qb) hwk
  exact ⟨w,hw,S.atomic.eq_trans ea (S.atomic.eq_symm eb)⟩

/-- Intersection in product forcing, with *both* witnesses restricted
to their respective supports and the name-rank bound retained. -/
theorem intersection_product (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hσ : G.Local s σ) (hτ : G.Local t τ) (he : S.atomic.EqF (d,v) σ τ) :
    ∃ η : S.Name, G.Local r η ∧ nameRank η.raw ≤ nameRank σ.raw ∧
      S.atomic.EqF (G.trigger d s) η σ ∧ S.atomic.EqF (G.trigger d t) η τ := by
  have he' := G.decision (G.stable_eq (G.local_mono hvs hσ) (G.local_mono hvt hτ))
    le_rfl he
  have coh := G.coherent h hvs hvt (foot_cut G.endpts (G.labels v) d) hσ hτ he'
  obtain ⟨η,hη,hr,hs⟩ := mix_orbit (G.rootSupport r) (G.openTrigger _ _) coh
  have ht := G.decision (G.stable_eq (G.local_mono h.right hη) hτ) hvt
    (S.atomic.eq_trans
      (S.atomic.eq_mono (show (d,v) ≤ G.trigger (G.restrict d v) s from
        ⟨(le_cut _ _ _).trans (le_cut _ _ _),hvs⟩) hs) he)
  rw [cut_cut G.endpts (G.anti hvs)] at hs
  exact ⟨η,hη,hr,hs,ht⟩

/-- Intersection after fixing the first filter. This statement applies
to every filter. Genericity is only needed to extract witnesses from
semantic truths in an extension. -/
theorem intersection {F : GenericFilter (Data Val)}
    (h : Meets G.labels r s t) (hvs : v ≤ s) (hvt : v ≤ t)
    (hσ : G.Local s σ) (hτ : G.Local t τ) (he : EqFirst S F v σ τ) :
    ∃ η : S.Name, G.Local r η ∧ nameRank η.raw ≤ nameRank σ.raw ∧
      EqFirst S F s η σ ∧ EqFirst S F t η τ := by
  obtain ⟨d,hd,he⟩ := he
  obtain ⟨η,hη,hr,hs,ht⟩ := G.intersection_product h hvs hvt hσ hτ he
  exact ⟨η,hη,hr,⟨d,hd,S.atomic.eq_mono
    (show (d,s) ≤ G.trigger d s from ⟨le_cut _ _ _,le_rfl⟩) hs⟩,
    ⟨d,hd,S.atomic.eq_mono (show (d,t) ≤ G.trigger d t from ⟨le_cut _ _ _,le_rfl⟩) ht⟩⟩

end Geometry

end

end Halving.Locality
