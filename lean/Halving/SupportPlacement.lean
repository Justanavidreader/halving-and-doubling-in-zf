/- Paper reference: Halving-and-doubling.latex, §3.
Compatible small partial placements extend to permutations avoiding prescribed labels. -/

import Halving.Support
import Halving.LocalityGeometry

/-!
# Extension of prescribed placements

A pair of small prescriptions may be imposed simultaneously if their
overlap is fixed and their images overlap only there. The remaining
labels in a small set can then avoid a second specified small set.
-/

namespace Halving.Support

open scoped Cardinal
open Halving.Locality
noncomputable section
universe u

section Placement
variable {X : Type u}

/-- A small partial injection extends to a permutation by matching complements. -/
theorem extend_injOn {A : Set X} {f : X → X} (hf : Set.InjOn f A)
    (ha : #A ≤ ℵ₁) (hx : ℵ₁ < #X) :
    ∃ π : Equiv.Perm X, ∀ x ∈ A, π x = f x := by
  classical
  let : Infinite X := Cardinal.infinite_iff.mpr
    ((Cardinal.aleph0_le_aleph 1).trans hx.le)
  have hd : #(Aᶜ : Set X) = #((f '' A)ᶜ : Set X) := by
    rw [Cardinal.mk_compl_of_infinite A (ha.trans_lt hx),
      Cardinal.mk_compl_of_infinite _ ((Cardinal.mk_image_le.trans ha).trans_lt hx)]
  obtain ⟨e⟩ := Cardinal.eq.mp hd
  refine ⟨(Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr
    (hf.bijOn_image.equiv f) e).trans (Equiv.Set.sumCompl _)), ?_⟩
  intro x h
  rw [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem h]
  rfl

/-- Construct a permutation on one level. -/
private theorem placeAt (hx : Nonempty X → ℵ₁ < #X)
    {A B V Y : Set X} (ha : A ⊆ V) (hb : B ⊆ V)
    (hv : #V ≤ ℵ₁) (hy : #Y ≤ ℵ₁) (g k : Equiv.Perm X)
    (hag : ∀ x ∈ A ∩ B, g x = k x)
    (hinj : ∀ x ∈ A, ∀ y ∈ B, g x = k y → x = y) :
    ∃ π : Equiv.Perm X, (∀ x ∈ A, π x = g x) ∧ (∀ x ∈ B, π x = k x) ∧
      ∀ x ∈ V, x ∉ A → x ∉ B → π x ∉ Y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr h =>
    have hsize := hx h
    let : Infinite X := Cardinal.infinite_iff.mpr
      ((Cardinal.aleph0_le_aleph 1).trans hsize.le)
    let Z := Y ∪ (g '' A ∪ k '' B)
    have hz : #Z ≤ ℵ₁ := small_union hy (small_union
      (Cardinal.mk_image_le.trans ((Cardinal.mk_le_mk_of_subset ha).trans hv))
      (Cardinal.mk_image_le.trans ((Cardinal.mk_le_mk_of_subset hb).trans hv)))
    have hle : #X ≤ #(Zᶜ : Set X) := (Cardinal.mk_compl_of_infinite Z (hz.trans_lt hsize)).ge
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
    let f (x : X) := if x ∈ A then g x else if x ∈ B then k x else (e x).val
    have ga {x : X} (h : x ∈ A) : f x = g x := ite_eq_left h
    have kb {x : X} (h : x ∈ B) : f x = k x := by
      by_cases hx : x ∈ A
      · exact (ga hx).trans (hag _ ⟨hx,h⟩)
      · simp [f, hx, h]
    have ee {x : X} (xa : x ∉ A) (xb : x ∉ B) : f x = (e x).val := by simp [f, xa, xb]
    have fresh {x : X} (xa : x ∉ A) (xb : x ∉ B) : f x ∉ Z := ee xa xb ▸ (e x).property
    have hits {x : X} (ha : x ∈ A ∪ B) : f x ∈ Z := by
      rcases ha with a | b
      · exact Or.inr (Or.inl ⟨x, a, (ga a).symm⟩)
      · exact Or.inr (Or.inr ⟨x, b, (kb b).symm⟩)
    have inj : Set.InjOn f V := by
      intro x _ y _ he
      by_cases xx : x ∈ A ∪ B
      · have yy : y ∈ A ∪ B := by
          by_contra hn
          exact fresh (fun hy => hn (Or.inl hy)) (fun hy => hn (Or.inr hy)) (he ▸ hits xx)
        rcases xx with xa|xb <;> rcases yy with ya|yb
        · exact g.injective ((ga xa).symm.trans (he.trans (ga ya)))
        · exact hinj _ xa _ yb ((ga xa).symm.trans (he.trans (kb yb)))
        · exact (hinj _ ya _ xb ((ga ya).symm.trans (he.symm.trans (kb xb)))).symm
        · exact k.injective ((kb xb).symm.trans (he.trans (kb yb)))
      · obtain ⟨xa, xb⟩ := not_or.mp xx
        have yy : y ∉ A ∪ B := fun hy => fresh xa xb (he.symm ▸ hits hy)
        obtain ⟨ya, yb⟩ := not_or.mp yy
        exact e.injective (Subtype.ext ((ee xa xb).symm.trans (he.trans (ee ya yb))))
    obtain ⟨π, hπ⟩ := extend_injOn inj hv hsize
    refine ⟨π, fun x h => (hπ _ (ha h)).trans (ga h), fun x h => (hπ _ (hb h)).trans (kb h), ?_⟩
    intro x xv xa xb
    rw [hπ _ xv]
    exact fun hy => fresh xa xb (Or.inl hy)


/-- Every occupied level has more labels than the support bound. -/
def LargeLevels (h : X → ℕ) : Prop := ∀ x, ℵ₁ < #{y : X // h y = h x}

/-- Extend prescriptions on one side of the labels, respecting all levels. -/
theorem placePool {L : Type u} (h : X → ℕ) (hx : LargeLevels h)
    (label : X → L) (hlabel : Function.Injective label)
    {A B V Y : Set L} (ha : A ⊆ V) (hb : B ⊆ V)
    (hv : #V ≤ ℵ₁) (hy : #Y ≤ ℵ₁) (g k : Equiv.Perm X)
    (hg : ∀ x, h (g x) = h x) (hk : ∀ x, h (k x) = h x)
    (hag : ∀ x, label x ∈ A ∩ B → g x = k x)
    (hinj : ∀ x, label x ∈ A → ∀ y, label y ∈ B → g x = k y → x = y) :
    ∃ π : Equiv.Perm X, (∀ x, h (π x) = h x) ∧
      (∀ x, label x ∈ A → π x = g x) ∧ (∀ x, label x ∈ B → π x = k x) ∧
      ∀ x, label x ∈ V → label x ∉ A → label x ∉ B → label (π x) ∉ Y := by
  classical
  let R (n : ℕ) := {x : X // h x = n}
  let b (n : ℕ) : R n → L := fun x => label x.val
  let p (n : ℕ) : Equiv.Perm (R n) :=
    g.subtypeEquiv (fun x => by rw [hg])
  let q (n : ℕ) : Equiv.Perm (R n) :=
    k.subtypeEquiv (fun x => by rw [hk])
  have hsize (n : ℕ) : Nonempty (R n) → ℵ₁ < #(R n) := by
    rintro ⟨⟨x, rfl⟩⟩; exact hx x
  have bi (n : ℕ) : Function.Injective (b n) :=
    fun x y e => Subtype.ext (hlabel e)
  have ht (n : ℕ) := placeAt (hsize n) (Set.preimage_mono (f := b n) ha)
    (Set.preimage_mono (f := b n) hb)
    ((Cardinal.mk_preimage_of_injective _ _ (bi n)).trans hv)
    ((Cardinal.mk_preimage_of_injective _ _ (bi n)).trans hy) (p n) (q n)
    (fun x h => Subtype.ext (hag x.val h))
    (fun x xa y yb e => Subtype.ext (hinj _ xa _ yb (congrArg Subtype.val e)))
  choose π hπ using ht
  let P : Equiv.Perm X := (Equiv.sigmaFiberEquiv h).symm.trans
    ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv h))
  let x' (x : X) : R (h x) := ⟨x, rfl⟩
  refine ⟨P, fun x => (π _ (x' x)).property, ?_, ?_, ?_⟩
  · intro x xa; exact congrArg Subtype.val ((hπ _).1 (x' x) xa)
  · intro x xb; exact congrArg Subtype.val ((hπ _).2.1 (x' x) xb)
  · intro x xv xa xb; exact (hπ _).2.2 (x' x) xv xa xb

end Placement

section Motions
variable {I S : Type u} {h : I → ℕ} {t : S → ℕ}

private theorem agree_smul (g k : Motion h t) {i : I}
    (hp : k.permI i = g.permI i) (hr : k.rot (g.permI i) = g.rot (g.permI i))
    (x : Cycles.C (h i)) :
    k • (⟨i,x⟩ : Cycles.Point h) = g • (⟨i,x⟩ : Cycles.Point h) := by
  rw [Motion.smul_mk, Motion.smul_mk, ← hr]
  suffices ∀ j, ∀ e : h i = h j, j = g.permI i →
      (⟨j, change e x + k.rot j⟩ : Cycles.Point h) =
        ⟨g.permI i, change (g.levelI i).symm x + k.rot (g.permI i)⟩ from this _ _ hp
  rintro j e he; subst j; rfl

theorem inv_mul_mem_Fix (g k : Motion h t) {A : Set (I ⊕ S)}
    (hp : ∀ l ∈ A, k.labels l = g.labels l)
    (hr : ∀ i, Sum.inl i ∈ A → k.rot (g.permI i) = g.rot (g.permI i)) :
    g⁻¹ * k ∈ Fix h t A := by
  constructor
  · intro l hl
    rw [Motion.mul_labels, Motion.inv_labels, Equiv.Perm.mul_apply, hp _ hl]
    simp
  · rintro ⟨i,x⟩ hi
    rw [mul_smul, agree_smul g k (Sum.inl.inj (hp (.inl i) hi)) (hr i hi), inv_smul_smul]

/-- Extend two placements, including all their prescribed rotations,
and put every other label of V outside Y. -/
theorem place (hi : LargeLevels h) (hs : LargeLevels t)
    {C A B V Y : Set (I ⊕ S)} (_ca : C ⊆ A) (_cb : C ⊆ B)
    (av : A ⊆ V) (bv : B ⊆ V) (hv : #V ≤ ℵ₁) (hy : #Y ≤ ℵ₁) (overlap : A ∩ B ⊆ C)
    {g k : Motion h t} (hg : g ∈ Fix h t C) (hk : k ∈ Fix h t C)
    (image : g.labels '' A ∩ k.labels '' B ⊆ C) :
    ∃ u : Motion h t, g⁻¹ * u ∈ Fix h t A ∧ k⁻¹ * u ∈ Fix h t B ∧
      u.labels '' V ∩ Y ⊆ g.labels '' A ∪ k.labels '' B := by
  have agree (l) (hl : l ∈ A ∩ B) : g.labels l = k.labels l :=
    (hg.1 _ (overlap hl)).trans (hk.1 _ (overlap hl)).symm
  have inj (l) (la : l ∈ A) (m) (mb : m ∈ B) (he : g.labels l = k.labels m) : l = m := by
    have hc : g.labels l ∈ C := image ⟨⟨l,la,rfl⟩,⟨m,mb,he.symm⟩⟩
    exact (g.labels.injective (hg.1 _ hc).symm).trans
      (k.labels.injective ((hk.1 _ hc).trans he))
  obtain ⟨π, hπ, hπa, hπb, hπy⟩ := placePool h hi Sum.inl Sum.inl_injective av bv hv hy
    g.permI k.permI g.levelI k.levelI
    (fun _ e => Sum.inl.inj (agree _ e))
    (fun _ x _ y e => Sum.inl.inj (inj _ x _ y (congrArg Sum.inl e)))
  obtain ⟨ρ, hρ, hρa, hρb, hρy⟩ := placePool t hs Sum.inr Sum.inr_injective av bv hv hy
    g.permS k.permS g.levelS k.levelS
    (fun _ e => Sum.inr.inj (agree _ e))
    (fun _ x _ y e => Sum.inr.inj (inj _ x _ y (congrArg Sum.inr e)))
  let U := indices (g.labels '' A)
  let W := indices (k.labels '' B)
  let u : Motion h t := ⟨restrict U g.rot + restrict W k.rot, π, ρ, hπ, hρ⟩
  have ua (l) (hl : l ∈ A) : u.labels l = g.labels l := by
    cases l with
    | inl i => exact congrArg Sum.inl (hπa i hl)
    | inr s => exact congrArg Sum.inr (hρa s hl)
  have ub (l) (hl : l ∈ B) : u.labels l = k.labels l := by
    cases l with
    | inl i => exact congrArg Sum.inl (hπb i hl)
    | inr s => exact congrArg Sum.inr (hρb s hl)
  have ur (i) : u.rot i = restrict U g.rot i + restrict W k.rot i := rfl
  refine ⟨u, inv_mul_mem_Fix g u ua ?_, inv_mul_mem_Fix k u ub ?_, ?_⟩
  · intro i ia
    have ha : g.permI i ∈ U := ⟨.inl i, ia, rfl⟩
    rw [ur, restrict_mem _ ha]
    by_cases hb : g.permI i ∈ W
    · rw [restrict_mem _ hb, (mem_Fix.mp hk).2 _ (image ⟨ha,hb⟩), add_zero]
    · rw [restrict_notMem _ hb, add_zero]
  · intro i ib
    have hb : k.permI i ∈ W := ⟨.inl i, ib, rfl⟩
    rw [ur, restrict_mem _ hb]
    by_cases ha : k.permI i ∈ U
    · rw [restrict_mem _ ha, (mem_Fix.mp hg).2 _ (image ⟨ha,hb⟩), zero_add]
    · rw [restrict_notMem _ ha, zero_add]
  · rintro _ ⟨⟨l,lv,rfl⟩,ly⟩
    by_cases la : l ∈ A
    · exact Or.inl ⟨l, la, (ua l la).symm⟩
    by_cases lb : l ∈ B
    · exact Or.inr ⟨l, lb, (ub l lb).symm⟩
    cases l with
    | inl i => exact (hπy i lv la lb ly).elim
    | inr s => exact (hρy s lv la lb ly).elim

/-- The motion fields required by the product locality argument. -/
def labelMotions (hi : LargeLevels h) (hs : LargeLevels t) :
    Motions (Motion h t) (I ⊕ S) where
  perm := ⟨⟨Motion.labels, Motion.one_labels⟩, Motion.mul_labels⟩
  fix := Fix h t
  anti := Fix_antitone h t
  place := place hi hs

end Motions
end
end Halving.Support
