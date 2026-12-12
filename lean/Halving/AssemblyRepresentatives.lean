/- Paper reference: Halving-and-doubling.latex, §5.2, (3).
A stable ideal supplies representatives at every permitted subdiagram at the same
condition. -/

import Halving.AssemblyStability
import Halving.CodesAction
import Halving.LocalityTransport

/-!
# Simultaneous representatives for a stabilized ideal

Once the ideal of one name is fixed, one list of names on all of its
positions works in every first filter through the condition. Each name
is read at an actual weaker position, then included in the required one.
The same data condition witnesses all of the comparisons.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality.Geometry

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {base : D} {X : S.Name} {α : Ordinal.{u}} {x y : S.Name} {r s : Set.Iic base}
  {d e : Data Val}

theorem atData_incl {s t : D} (a : t ≤ s) (hx : G.AtData X α d s x) :
    G.AtData X α d t x :=
  ⟨G.local_mono a hx.1, hx.2.1,
    S.atomic.mem_mono (show (d, t) ≤ (d, s) from ⟨le_rfl, a⟩) hx.2.2⟩

theorem stableIdeal_mono (h : e ≤ d) (stable : G.StableIdeal X α r x d) :
    G.StableIdeal X α r x e :=
  fun c hc => (stable c (hc.trans h)).trans (stable e h).symm

variable (hX : G.Local base X) (hc : G.InCone base)

include hX hc in
theorem idealAt_incl (hx : G.AtData X α d r.val x) (a : s ≤ r) :
    G.idealAt X α s x d = G.idealAt X α r x d := by
  let A := G.localNames (principal d) α hX hc
  have hs := G.idealAt_eq_principal hX hc (r := s) (G.atData_incl a hx)
  have hr := G.idealAt_eq_principal hX hc (r := r) hx
  exact hs.trans ((A.system.ideal_incl a (A.name x (hx.adm (principal_self d)))).trans hr.symm)

include hX hc in
theorem idealAt_congr (hx : G.AtData X α d r.val x) (hy : G.AtData X α d r.val y)
    (he : S.atomic.EqF (d, r.val) x y) :
    G.idealAt X α r x d = G.idealAt X α r y d := by
  let A := G.localNames (principal d) α hX hc
  have eq := (A.name_eq (r := r) (hx.adm (principal_self d)) (hy.adm (principal_self d))).mpr
    ⟨d, principal_self d, he⟩
  exact (G.idealAt_eq_principal hX hc (r := r) hx).trans
    ((congrArg (A.system.ideal r) eq).trans (G.idealAt_eq_principal hX hc (r := r) hy).symm)

include hX hc in
theorem stableIdeal_incl (hx : G.AtData X α d r.val x) (stable : G.StableIdeal X α r x d)
    (a : s ≤ r) : G.StableIdeal X α s x d := by
  intro c hcd
  rw [G.idealAt_incl hX hc (G.atData_mono hcd hx) a, G.idealAt_incl hX hc hx a, stable c hcd]

include hX hc in
theorem stableIdeal_congr (hx : G.AtData X α d r.val x) (hy : G.AtData X α d r.val y)
    (he : S.atomic.EqF (d, r.val) x y) (stable : G.StableIdeal X α r x d) :
    G.StableIdeal X α r y d := by
  intro c hcd
  have h := S.atomic.eq_mono (show (c, r.val) ≤ (d, r.val) from ⟨hcd, le_rfl⟩) he
  rw [← G.idealAt_congr hX hc (r := r) (G.atData_mono hcd hx) (G.atData_mono hcd hy) h,
    ← G.idealAt_congr hX hc (r := r) hx hy he, stable c hcd]

/-- A principal first filter is carried to the principal filter generated
by the transported data condition. -/
theorem carries_principal (g : Γ) (d : Data Val) :
    G.Carries (principal d) (principal (G.onR g d)) g :=
  fun _ => (G.onR g).le_iff_le.symm

theorem atData_move (hG : G.Equivariant) (g : Γ) {s : D}
    (hx : G.AtData X α d s x) :
    G.AtData (g • X) α (G.onR g d) (G.onD g s) (g • x) := by
  have hm := (S.mem_symmetry g _ _ _).mp hx.2.2
  rw [G.move] at hm
  exact ⟨(G.local_iff hG g s x).mp hx.1, (nameRank_smul g x).le.trans hx.2.1, hm⟩

include hX hc in
theorem idealAt_move (hG : G.Equivariant) {g : Γ}
    (hb : G.onD g base = base) (hfix : g • X = X) (hx : G.AtData X α d r.val x) :
    G.idealAt X α (G.coneIso hb r) (g • x) (G.onR g d) =
      G.coneIso hb '' G.idealAt X α r x d := by
  have hx' := G.atData_move hG g hx
  rw [hfix] at hx'
  let T := G.transport hG (G.carries_principal g d) hb hfix α hX hX hc hc
  let A := G.localNames (principal d) α hX hc
  have e := T.ideal_rep (r := r) (A.name x (hx.adm (principal_self d)))
  have h := G.idealAt_eq_principal hX hc (r := r) hx
  exact (G.idealAt_eq_principal hX hc (r := G.coneIso hb r) hx').trans
    (e.trans (congrArg (Set.image (G.coneIso hb)) h.symm))

include hX hc in
theorem stableIdeal_move (hG : G.Equivariant) {g : Γ}
    (hb : G.onD g base = base) (hfix : g • X = X) (hx : G.AtData X α d r.val x)
    (stable : G.StableIdeal X α r x d) :
    G.StableIdeal X α (G.coneIso hb r) (g • x) (G.onR g d) := by
  intro c hcd
  obtain ⟨a, rfl⟩ := (G.onR g).surjective c
  have had := (G.onR g).le_iff_le.mp hcd
  rw [G.idealAt_move hX hc hG hb hfix (r := r) (G.atData_mono had hx),
    G.idealAt_move hX hc hG hb hfix (r := r) hx, stable a had]

/-- Simultaneous choices for any designated presentation of the ideal.
There is no need to strengthen separately along the chosen chain. -/
theorem representatives_of_eq (hx : G.AtData X α d r.val x)
    (stable : G.StableIdeal X α r x d) {I : Set (Set.Iic base)} (eq : G.idealAt X α r x d = I) :
    ∃ f : I → S.Name, (∀ s : I, G.AtData X α d s.val.val (f s)) ∧
      ∀ F : GenericFilter (Data Val), d ∈ F →
        let A := G.localNames F α hX hc
        ∃ p : A.system.CanonicalFibre I, A.Represents r x p ∧
          ∀ s : I, A.Represents s.val (f s) p := by
  have rep (s : I) : ∃ t : Set.Iic base, r ≤ t ∧ s.val ≤ t ∧ ∃ y : S.Name,
      G.AtData X α d t.val y ∧ S.atomic.EqF (d, r.val) y x := eq.symm ▸ s.property
  choose t hrt hst f hf he using rep
  refine ⟨f, fun s => G.atData_incl (hst s) (hf s), ?_⟩
  intro F hd A
  have h := (G.ideal_eq_of_stable F hd hX hc (hx.adm hd) stable).trans eq
  obtain ⟨p, hp⟩ := LocalNames.Represents.of_ideal h
  refine ⟨p, hp, ?_⟩
  intro s
  have ha : A.adm (t s) (f s) := (hf s).adm hd
  have hs : A.system.Same (A.name (f s) (A.mono (hst s) ha)) (A.name x (hx.adm hd)) :=
    ⟨t s, hst s, hrt s, A.name (f s) ha, rfl,
      (A.name_eq _ _).mpr ⟨d, hd, he s⟩⟩
  have hs' : A.system.Same (A.name x (hx.adm hd)) (p.val s.val s.property).val := by
    rw [hp.at_pos hp.mem (hx.adm hd)]
    exact p.property.2 r hp.mem s.val s.property
  exact ⟨s.property, A.mono (hst s) ha, (hs.trans hs').eq⟩

theorem representatives (hx : G.AtData X α d r.val x) (stable : G.StableIdeal X α r x d) :
    let I := G.idealAt X α r x d
    ∃ f : I → S.Name, (∀ s : I, G.AtData X α d s.val.val (f s)) ∧
      ∀ F : GenericFilter (Data Val), d ∈ F →
        let A := G.localNames F α hX hc
        ∃ p : A.system.CanonicalFibre I, A.Represents r x p ∧
          ∀ s : I, A.Represents s.val (f s) p :=
  G.representatives_of_eq hX hc hx stable rfl

end
end Halving.Locality.Geometry
