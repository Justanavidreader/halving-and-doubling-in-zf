/- Paper reference: Halving-and-doubling.latex, §§5.2 and 7.2.
One stable element can be read on any position in its ideal. -/

import Halving.AssemblyRepresentatives

/-!
# Reading a stabilized point on a different diagram

The comparison uses a name at one common weaker position. Its two
equalities are forced at the current data condition, so the same reading
survives strengthening. The existing intersection argument supplies
transitivity.
-/

open OAI.PartitionConsistency.SetForcingNames

namespace Halving.Locality.Geometry

noncomputable section

universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} {G : Geometry S L} {base : D}
  {X : S.Name} {α : Ordinal.{u}} {I : Set (Set.Iic base)}
  {d e : Data Val} {r s t : Set.Iic base} {x y z : S.Name}

/-- At the given data condition the name is admissible, and it has
the designated ideal on every refinement. -/
def StableAt (G : Geometry S L) (X : S.Name) (α : Ordinal.{u})
    (I : Set (Set.Iic base)) (d : Data Val) (r : Set.Iic base) (x : S.Name) : Prop :=
  G.AtData X α d r.val x ∧ ∀ e ≤ d, G.idealAt X α r x e = I

/-- Both local names read one admissible name from a common weakening. -/
def RelatedAt (G : Geometry S L) (X : S.Name) (α : Ordinal.{u})
    (d : Data Val) (r s : Set.Iic base) (x y : S.Name) : Prop :=
  ∃ t : Set.Iic base, r ≤ t ∧ s ≤ t ∧ ∃ a : S.Name, G.AtData X α d t.val a ∧
    S.atomic.EqF (d, r.val) x a ∧ S.atomic.EqF (d, s.val) y a

theorem StableAt.ideal_eq (h : G.StableAt X α I d r x) :
    G.idealAt X α r x d = I := h.2 d le_rfl

theorem StableAt.mono_data (h : G.StableAt X α I d r x) (le : e ≤ d) :
    G.StableAt X α I e r x :=
  ⟨G.atData_mono le h.1, fun _ hf => h.2 _ (hf.trans le)⟩

theorem RelatedAt.symm (h : G.RelatedAt X α d r s x y) :
    G.RelatedAt X α d s r y x := by
  obtain ⟨t, hrt, hst, a, ha, hx, hy⟩ := h
  exact ⟨t, hst, hrt, a, ha, hy, hx⟩

theorem RelatedAt.mono_data (h : G.RelatedAt X α d r s x y) (le : e ≤ d) :
    G.RelatedAt X α e r s x y := by
  obtain ⟨t, hrt, hst, a, ha, hx, hy⟩ := h
  exact ⟨t, hrt, hst, a, G.atData_mono le ha,
    S.atomic.eq_mono (show (e, r.val) ≤ (d, r.val) from ⟨le, le_rfl⟩) hx,
    S.atomic.eq_mono (show (e, s.val) ≤ (d, s.val) from ⟨le, le_rfl⟩) hy⟩

theorem RelatedAt.mono_left (h : G.RelatedAt X α d r s x y) (le : t ≤ r) :
    G.RelatedAt X α d t s x y := by
  obtain ⟨u, hru, hsu, a, ha, hx, hy⟩ := h
  exact ⟨u, le.trans hru, hsu, a, ha, S.atomic.eq_mono (show (d, t.val) ≤ (d, r.val) from ⟨le_rfl, le⟩) hx, hy⟩

theorem RelatedAt.mono_right (h : G.RelatedAt X α d r s x y) (le : t ≤ s) :
    G.RelatedAt X α d r t x y :=
  (h.symm.mono_left le).symm

theorem RelatedAt.eq (h : G.RelatedAt X α d r r x y) :
    S.atomic.EqF (d, r.val) x y := by
  obtain ⟨_, _, _, _, _, hx, hy⟩ := h
  exact S.atomic.eq_trans hx (S.atomic.eq_symm hy)

theorem RelatedAt.of_eq (hx : G.AtData X α d r.val x)
    (he : S.atomic.EqF (d, r.val) x y) : G.RelatedAt X α d r r x y :=
  ⟨r, le_rfl, le_rfl, x, hx, S.atomic.eq_refl _ _, S.atomic.eq_symm he⟩

theorem atData_of_principal {d : Data Val} {s : D}
    (h : G.Admissible (principal d) X α s x) : G.AtData X α d s x := by
  obtain ⟨hl, hr, e, he, hm⟩ := h
  exact ⟨hl, hr, S.atomic.mem_mono (show (d, s) ≤ (e, s) from ⟨he, le_rfl⟩) hm⟩

theorem eqF_of_principal {d : Data Val} {s : D} (h : EqFirst S (principal d) s x y) :
    S.atomic.EqF (d, s) x y := by
  obtain ⟨e, he, heq⟩ := h
  exact S.atomic.eq_mono (show (d, s) ≤ (e, s) from ⟨he, le_rfl⟩) heq

variable (hX : G.Local base X) (hc : G.InCone base)

theorem RelatedAt.same (h : G.RelatedAt X α d r s x y)
    (hx : G.AtData X α d r.val x) (hy : G.AtData X α d s.val y) :
    let A := G.localNames (principal d) α hX hc
    A.system.Same (A.name x (hx.adm (principal_self d))) (A.name y (hy.adm (principal_self d))) := by
  intro A
  obtain ⟨t, hrt, hst, a, ha, ex, ey⟩ := h
  have hat : A.adm t a := ha.adm (principal_self d)
  exact ⟨t, hrt, hst, A.name a hat,
    (A.name_eq (A.mono hrt hat) _).mpr ⟨d, principal_self d, S.atomic.eq_symm ex⟩,
    (A.name_eq (A.mono hst hat) _).mpr ⟨d, principal_self d, S.atomic.eq_symm ey⟩⟩

theorem RelatedAt.of_same {hx : G.AtData X α d r.val x} {hy : G.AtData X α d s.val y}
    (h : let A := G.localNames (principal d) α hX hc
      A.system.Same (A.name x (hx.adm (principal_self d))) (A.name y (hy.adm (principal_self d)))) :
    G.RelatedAt X α d r s x y := by
  let A := G.localNames (principal d) α hX hc
  obtain ⟨t, hrt, hst, a, ex, ey⟩ := h
  obtain ⟨b, hb, rfl⟩ := A.exists_name a
  have ex' := (A.name_eq (A.mono hrt hb) (hx.adm (principal_self d))).mp ex
  have ey' := (A.name_eq (A.mono hst hb) (hy.adm (principal_self d))).mp ey
  exact ⟨t, hrt, hst, b, atData_of_principal hb, S.atomic.eq_symm (eqF_of_principal ex'),
    S.atomic.eq_symm (eqF_of_principal ey')⟩

include hX hc

/-- The middle readings make a common strengthening of the two witness
diagrams. Intersecting the witnesses gives one comparison of the outer
readings at the same data condition. -/
theorem RelatedAt.trans (h : G.RelatedAt X α d r s x y) (h' : G.RelatedAt X α d s t y z) :
    G.RelatedAt X α d r t x z := by
  obtain ⟨u, hru, hsu, a, ha, hxa, hya⟩ := h
  obtain ⟨v, hsv, htv, b, hb, hyb, hzb⟩ := h'
  let A := G.localNames (principal d) α hX hc
  have he : A.eq s a b :=
    ⟨d, principal_self d, S.atomic.eq_trans (S.atomic.eq_symm hya) hyb⟩
  obtain ⟨w, huw, hvw, c, hca, hcb, hcc⟩ :=
    A.inter hsu hsv (ha.adm (principal_self d)) (hb.adm (principal_self d)) he
  exact ⟨w, hru.trans huw, htv.trans hvw, c, atData_of_principal hca,
    S.atomic.eq_trans hxa (S.atomic.eq_symm (S.atomic.eq_mono
      (show (d, r.val) ≤ (d, u.val) from ⟨le_rfl, hru⟩) (eqF_of_principal hcb))),
    S.atomic.eq_trans hzb (S.atomic.eq_symm (S.atomic.eq_mono
      (show (d, t.val) ≤ (d, v.val) from ⟨le_rfl, htv⟩) (eqF_of_principal hcc)))⟩

theorem RelatedAt.ideal_eq (h : G.RelatedAt X α d r s x y)
    (hx : G.AtData X α d r.val x) (hy : G.AtData X α d s.val y) :
    G.idealAt X α r x d = G.idealAt X α s y d := by
  let A := G.localNames (principal d) α hX hc
  rw [G.idealAt_eq_principal hX hc hx, G.idealAt_eq_principal hX hc hy]
  exact (RelatedAt.same hX hc h hx hy).ideal_eq

theorem StableAt.mono_diagram (h : G.StableAt X α I d r x) (le : s ≤ r) :
    G.StableAt X α I d s x := by
  refine ⟨G.atData_incl le h.1, fun e he => ?_⟩
  exact (G.idealAt_incl hX hc (G.atData_mono he h.1) le).trans (h.2 e he)

theorem StableAt.congr (h : G.StableAt X α I d r x) (ha : G.AtData X α d r.val y)
    (he : S.atomic.EqF (d, r.val) x y) : G.StableAt X α I d r y := by
  refine ⟨ha, fun e hd => ?_⟩
  have he' := S.atomic.eq_mono (show (e, r.val) ≤ (d, r.val) from ⟨hd, le_rfl⟩) he
  rw [← G.idealAt_congr hX hc (G.atData_mono hd h.1) (G.atData_mono hd ha) he', h.2 e hd]

/-- Once the ideal is fixed, any one of its positions has a stable name
for the same point at the original data condition. -/
theorem StableAt.related (h : G.StableAt X α I d r x) (hs : s ∈ I) :
    ∃ y, G.StableAt X α I d s y ∧ G.RelatedAt X α d r s x y := by
  obtain ⟨t, hrt, hst, y, hy, he⟩ : s ∈ G.idealAt X α r x d := h.ideal_eq.symm ▸ hs
  have ha : G.AtData X α d s.val y := G.atData_incl hst hy
  have hrel : G.RelatedAt X α d r s x y :=
    ⟨t, hrt, hst, y, hy, S.atomic.eq_symm he, S.atomic.eq_refl _ _⟩
  refine ⟨y, ⟨ha, fun e hd => ?_⟩, hrel⟩
  exact ((RelatedAt.ideal_eq hX hc (hrel.mono_data hd) (G.atData_mono hd h.1)
    (G.atData_mono hd ha)).symm.trans (h.2 e hd))

omit hX hc in
theorem RelatedAt.move (h : G.RelatedAt X α d r s x y) (hG : G.Equivariant)
    {g : Γ} (hb : G.onD g base = base) (hfix : g • X = X) :
    G.RelatedAt X α (G.onR g d) (G.coneIso hb r) (G.coneIso hb s) (g • x) (g • y) := by
  obtain ⟨t, hrt, hst, a, ha, ex, ey⟩ := h
  have ha' := G.atData_move hG g ha
  have ex' := (S.eq_symmetry g _ _ _).mp ex
  have ey' := (S.eq_symmetry g _ _ _).mp ey
  rw [hfix] at ha'
  rw [G.move] at ex' ey'
  exact ⟨G.coneIso hb t, (G.coneIso hb).monotone hrt, (G.coneIso hb).monotone hst,
    g • a, ha', ex', ey'⟩

theorem StableAt.move (h : G.StableAt X α I d r x) (hG : G.Equivariant)
    {g : Γ} (hb : G.onD g base = base) (hfix : g • X = X) :
    G.StableAt X α (G.coneIso hb '' I) (G.onR g d) (G.coneIso hb r) (g • x) := by
  have ha := G.atData_move hG g h.1
  rw [hfix] at ha
  refine ⟨ha, ?_⟩
  intro e he
  obtain ⟨c, rfl⟩ := (G.onR g).surjective e
  have hd := (G.onR g).le_iff_le.mp he
  rw [G.idealAt_move hX hc hG hb hfix (G.atData_mono hd h.1), h.2 c hd]

end

end Halving.Locality.Geometry
