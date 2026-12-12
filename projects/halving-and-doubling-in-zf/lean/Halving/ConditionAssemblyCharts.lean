/- Paper reference: Halving-and-doubling.latex, §§5.2 and 7.2.
An edge constructed at one position in an ideal is read at every position of that ideal. -/

import Halving.ConditionAssembly
import Halving.ConditionAssemblyRepresentatives

/-!
# Assembling the tests from one chart per ideal

A chart is used to construct the matching at a chosen position in an
ideal. Stabilization lets any other position read its stable points
in the chart at the same data condition. Transport only has to relate
the chosen chart to its image under a motion.
-/

open OAI.PartitionConsistency.SetForcingNames
open Halving.Locality Halving.Locality.Geometry

namespace Halving.Forcing

noncomputable section

universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

/-- The image of an ideal under a transport of its diagram cone. -/
def imageIdeal {D' : Type*} [PartialOrder D'] (e : D ≃o D') (I : Order.Ideal D) :
    Order.Ideal D' where
  carrier := e '' (I : Set D)
  lower' := by
    rintro w v h ⟨s, hs, rfl⟩
    have hv : e.symm v ≤ s := by simpa using e.symm.monotone h
    exact ⟨e.symm v, I.lower hv hs, e.apply_symm_apply v⟩
  nonempty' := I.nonempty.image _
  directed' := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hrt, hst⟩ := I.directed _ hr _ hs
    exact ⟨e t, ⟨t, ht, rfl⟩, e.monotone hrt, e.monotone hst⟩

/-- Partial matching tests at one designated scope in a single ideal. -/
structure ConditionChart (G : Geometry S L) (base : D) (X : S.Name)
    (I : Order.Ideal (Set.Iic base)) where
  scope : Set.Iic base
  scope_mem : scope ∈ I
  edge : Data Val → S.Name → S.Name → Prop
  mono : ∀ {d e x y}, e ≤ d → edge d x y → edge e x y
  endpoints : ∀ {d x y}, edge d x y →
    G.StableAt X (nameRank X.raw) I d scope x ∧ G.StableAt X (nameRank X.raw) I d scope y
  asymm : ∀ {d x y a b}, edge d x y → edge d a b →
    S.atomic.EqF (d, scope.val) x b → S.atomic.EqF (d, scope.val) y a → False
  single : ∀ {d x y a b}, (edge d x y ∨ edge d y x) → (edge d a b ∨ edge d b a) →
    S.atomic.EqF (d, scope.val) x a → S.atomic.EqF (d, scope.val) y b

namespace ConditionChart

variable {G : Geometry S L} {base : D} {X : S.Name} {I : Order.Ideal (Set.Iic base)}
  (A : ConditionChart G base X I)

def Covers (d₀ : Data Val) : Prop :=
  ∀ {d : Data Val} {x : S.Name}, d ≤ d₀ → G.StableAt X (nameRank X.raw) I d A.scope x →
    ∃ e ≤ d, ∃ y, A.edge e x y ∨ A.edge e y x

end ConditionChart

/-- Chart transport is checked at the scopes of the charts. The selected
scopes themselves can change under transport. -/
structure ConditionCharts (G : Geometry S L) (base : D) (X : S.Name) where
  local_input : G.Local base X
  cone : G.InCone base
  equivariant : G.Equivariant
  chart : ∀ I : Order.Ideal (Set.Iic base), ConditionChart G base X I
  support : Subgroup Γ
  small : support ∈ S.filter
  fixed : ∀ g ∈ support, g • X = X
  base_fixed : ∀ g ∈ support, G.onD g base = base
  move : ∀ g, ∀ hg : g ∈ support, ∀ I, ∀ {d a b}, (chart I).edge d a b →
    let e := G.coneIso (base_fixed g hg)
    let J := imageIdeal e I
    ∃ a' b', G.RelatedAt X (nameRank X.raw) (G.onR g d) (e (chart I).scope) (chart J).scope
        (g • a) a' ∧
      G.RelatedAt X (nameRank X.raw) (G.onR g d) (e (chart I).scope) (chart J).scope (g • b) b' ∧
      (chart J).edge (G.onR g d) a' b'

namespace ConditionCharts

variable {G : Geometry S L} {base : D} {X : S.Name} (A : ConditionCharts G base X)

/-- Read the chart edge on any position in the same stabilized ideal. -/
def test (d : Data Val) (r : Set.Iic base) (x y : S.Name) : Prop :=
  ∃ (I : Order.Ideal (Set.Iic base)) (a b : S.Name),
    G.StableAt X (nameRank X.raw) I d r x ∧ G.StableAt X (nameRank X.raw) I d r y ∧
    G.RelatedAt X (nameRank X.raw) d r (A.chart I).scope x a ∧
    G.RelatedAt X (nameRank X.raw) d r (A.chart I).scope y b ∧
    (A.chart I).edge d a b

variable {d e d₀ : Data Val} {r s : Set.Iic base} {x y z a b : S.Name}

private theorem test_mono (he : e ≤ d) (hs : s ≤ r) (h : A.test d r x y) :
    A.test e s x y := by
  obtain ⟨I, a, b, hx, hy, hxa, hyb, ht⟩ := h
  exact ⟨I, a, b, hx.mono_diagram A.local_input A.cone hs |>.mono_data he,
    hy.mono_diagram A.local_input A.cone hs |>.mono_data he,
    hxa.mono_left hs |>.mono_data he, hyb.mono_left hs |>.mono_data he,
    (A.chart I).mono he ht⟩

private theorem test_move (g : Γ) (hg : g ∈ A.support) (h : A.test d r x y) :
    A.test (G.onR g d) (G.coneIso (A.base_fixed g hg) r) (g • x) (g • y) := by
  obtain ⟨I, a, b, hx, hy, hxa, hyb, ht⟩ := h
  obtain ⟨a', b', ha, hb, ht'⟩ := A.move g hg I ht
  let e := G.coneIso (A.base_fixed g hg)
  refine ⟨imageIdeal e I, a', b', ?_, ?_, ?_, ?_, ht'⟩
  · exact hx.move A.local_input A.cone A.equivariant (A.base_fixed g hg) (A.fixed g hg)
  · exact hy.move A.local_input A.cone A.equivariant (A.base_fixed g hg) (A.fixed g hg)
  · exact (hxa.move A.equivariant (A.base_fixed g hg) (A.fixed g hg)).trans
      A.local_input A.cone ha
  · exact (hyb.move A.equivariant (A.base_fixed g hg) (A.fixed g hg)).trans
      A.local_input A.cone hb

include A in
private theorem compare {I J : Order.Ideal (Set.Iic base)}
    (hx : G.StableAt X (nameRank X.raw) I d r x) (hy : G.StableAt X (nameRank X.raw) J d r y)
    (he : S.atomic.EqF (d, r.val) x y) : I = J :=
  Order.Ideal.ext (hx.ideal_eq.symm.trans
    ((G.idealAt_congr A.local_input A.cone hx.1 hy.1 he).trans hy.ideal_eq))

include A in
private theorem compare_names (hx : G.AtData X (nameRank X.raw) d r.val x)
    (hxa : G.RelatedAt X (nameRank X.raw) d r s x a)
    (hyb : G.RelatedAt X (nameRank X.raw) d r s y b) (he : S.atomic.EqF (d, r.val) x y) :
    S.atomic.EqF (d, s.val) a b := by
  have hxy := RelatedAt.of_eq hx he
  exact ((hxa.symm.trans A.local_input A.cone hxy).trans A.local_input A.cone hyb).eq

private theorem test_asymm (h₁ : A.test d r x y) (h₂ : A.test d r a b)
    (ex : S.atomic.EqF (d, r.val) x b) (ey : S.atomic.EqF (d, r.val) y a) : False := by
  obtain ⟨I, x', y', hx, hy, hxx, hyy, hxy⟩ := h₁
  obtain ⟨J, a', b', ha, hb, haa, hbb, hab⟩ := h₂
  have e := A.compare hx hb ex
  subst J
  exact (A.chart I).asymm hxy hab (A.compare_names hx.1 hxx hbb ex)
    (A.compare_names hy.1 hyy haa ey)

private theorem read_neighbour (h : A.test d r x y ∨ A.test d r y x) :
    ∃ (I : Order.Ideal (Set.Iic base)) (a b : S.Name),
      G.StableAt X (nameRank X.raw) I d r x ∧ G.StableAt X (nameRank X.raw) I d r y ∧
      G.RelatedAt X (nameRank X.raw) d r (A.chart I).scope x a ∧
      G.RelatedAt X (nameRank X.raw) d r (A.chart I).scope y b ∧
      ((A.chart I).edge d a b ∨ (A.chart I).edge d b a) := by
  rcases h with ⟨I, a, b, hx, hy, hxa, hyb, ht⟩ | ⟨I, b, a, hy, hx, hyb, hxa, ht⟩
  · exact ⟨I, a, b, hx, hy, hxa, hyb, Or.inl ht⟩
  · exact ⟨I, a, b, hx, hy, hxa, hyb, Or.inr ht⟩

private theorem test_single (h₁ : A.test d r x y ∨ A.test d r y x)
    (h₂ : A.test d r a b ∨ A.test d r b a) (ex : S.atomic.EqF (d, r.val) x a) :
    S.atomic.EqF (d, r.val) y b := by
  obtain ⟨I, x', y', hx, hy, hxx, hyy, hxy⟩ := A.read_neighbour h₁
  obtain ⟨J, a', b', ha, _, haa, hbb, hab⟩ := A.read_neighbour h₂
  have e := A.compare hx ha ex
  subst J
  have he := (A.chart I).single hxy hab (A.compare_names hx.1 hxx haa ex)
  have hy' : G.AtData X (nameRank X.raw) d (A.chart I).scope.val y' := by
    exact hxy.elim (fun h => ((A.chart I).endpoints h).2.1) (fun h => ((A.chart I).endpoints h).1.1)
  exact A.compare_names hy' hyy.symm hbb.symm he

def tables : ConditionTables G base X where
  test := A.test
  support := A.support
  small := A.small
  fixed := A.fixed
  base_fixed := A.base_fixed
  mono := A.test_mono
  move g hg _ _ _ := A.test_move g hg
  endpoints := by
    rintro d r x y ⟨_, _, _, hx, hy, _, _, _⟩
    exact ⟨hx.1, hy.1⟩
  asymm := A.test_asymm
  single := A.test_single

/-- Stabilize one member's ideal, read it at the chart, and bring back the
chart's partner on the member's original diagram. -/
theorem tables_cover (chains : HasCofinalChains (Set.Iic base))
    (covers : ∀ I, (A.chart I).Covers d₀) : A.tables.Covers d₀ := by
  intro d r x hd hx
  obtain ⟨e, he, stable⟩ := G.stabilize_name A.local_input A.cone chains hx
  have hxe := G.atData_mono he hx
  obtain ⟨hne, hl, hdir⟩ := G.idealAt_properties A.local_input A.cone hxe
  let I : Order.Ideal (Set.Iic base) :=
    ⟨⟨G.idealAt X (nameRank X.raw) r x e, hl⟩, hne, hdir⟩
  have hxr : G.StableAt X (nameRank X.raw) I e r x := ⟨hxe, stable⟩
  have hr : r ∈ I := ⟨r, le_rfl, le_rfl, x, hxe, S.atomic.eq_refl _ _⟩
  obtain ⟨a, ha, hxa⟩ := hxr.related A.local_input A.cone (A.chart I).scope_mem
  obtain ⟨f, hf, b, hab⟩ := covers I (he.trans hd) ha
  have hb : G.StableAt X (nameRank X.raw) I f (A.chart I).scope b :=
    hab.elim (fun h => ((A.chart I).endpoints h).2) (fun h => ((A.chart I).endpoints h).1)
  obtain ⟨y, hy, hby⟩ := hb.related A.local_input A.cone hr
  exact ⟨f, hf.trans he, r, le_rfl, y,
    hab.imp (fun h => ⟨I, a, b, hxr.mono_data hf, hy, hxa.mono_data hf, hby.symm, h⟩)
      (fun h => ⟨I, b, a, hy, hxr.mono_data hf, hby.symm, hxa.mono_data hf, h⟩)⟩

end ConditionCharts

end

end Halving.Forcing
