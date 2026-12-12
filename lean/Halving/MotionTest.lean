/- Paper reference: Halving-and-doubling.latex, §4.
A fresh marker permutation combined with the high rotation replaces the two-step
restriction argument. -/

import Halving.MarkerGeometry
import Halving.SupportPlacement
import Halving.CyclesProduct
import Halving.Witness

/-!
# A direct product proof of the rotation test

One can move all the high markers in a *single* condition off its own
support at the same time as rotating the input. This lets us apply
symmetry on the product directly, without first deciding an edge over a
fixed first-stage generic.
-/
namespace Halving.Forcing

open Halving.Support Halving.Cycles
open scoped Cardinal
noncomputable section

universe u
variable {I J D B R : Type u} {h : I → ℕ} {t : J → ℕ} [PartialOrder D] [PartialOrder R]

private def usesMarkers (c : DataPoset h t B) : Set J :=
  {s | ∃ b, (Sum.inr s,b) ∈ c.1.dom} ∪ {s | ∃ j, (j,s) ∈ c.2.dom}

private theorem countMarkers (c : DataPoset h t B) : (usesMarkers c).Countable := by
  apply Set.Countable.union
  · apply ((c.1.countable_dom.image Prod.fst).preimage
      (Sum.inr_injective (α := I) (β := J))).mono
    rintro s ⟨b,hb⟩
    exact ⟨(Sum.inr s,b),hb,rfl⟩
  · apply (c.2.countable_dom.image Prod.snd).mono
    rintro s ⟨j,hj⟩
    exact ⟨(j,s),hj,rfl⟩

private theorem compat (c : DataPoset h t B) (g : Motion h t) (i : I) (n : ℕ)
    (hI : g.permI = 1) (rot : ∀ j, g.rot j = step h i n j)
    (fresh : ∀ s ∈ usesMarkers c, g.permS s ∈ usesMarkers c →
      g.permS s = s ∧ t s ≤ n) :
    ∃ e, e ≤ c ∧ e ≤ Motion.dataAction h t B g c := by
  have hb : c.1.Compatible (Motion.bitsAction h t B g c.1) := by
    apply (PartialAssignment.compatible_iff _ _).mpr
    rintro ⟨l,b⟩ ⟨hl,hm⟩
    obtain ⟨x,rfl⟩ := g.labels.surjective l
    rw [Motion.bitsAction_apply]
    have eq : g.labels x = x := by
      cases x with
      | inl j => simp [hI]
      | inr s =>
        have ha : (Sum.inr s,b) ∈ c.1.dom := by
          rw [PartialAssignment.mem_dom, ← Motion.bitsAction_apply g]
          exact hm
        rw [Motion.labels_inr] at hl ⊢
        exact congrArg Sum.inr (fresh s (.inl ⟨b,ha⟩) (.inl ⟨b,hl⟩)).1
    rw [eq]
  have ht : c.2.Compatible (Motion.tableAction h t g c.2) := by
    apply (PartialAssignment.compatible_iff _ _).mpr
    rintro ⟨j,s⟩ ⟨hl,hm⟩
    obtain ⟨s,rfl⟩ := g.permS.surjective s
    have hj : g.permI j = j := by simp [hI]
    have ha : (j,s) ∈ c.2.dom := by
      intro hz
      apply hm
      have e := g.tableAction_apply c.2 j s
      rw [hz,Option.map_none] at e
      rw [← hj]
      exact e
    obtain ⟨hs,hlev⟩ := fresh s (.inr ⟨j,ha⟩) (.inr ⟨j,hl⟩)
    have e := g.tableAction_apply c.2 j s
    have aux (l : I) (z : J) (el : h j = h l) (ez : t s = t z) (il : l = j) (iz : z = s) :
        (c.2.val (j,s)).map (fun x => change (congrArg₂ min el ez) x +
          reduce _ _ (g.rot l)) = c.2.val (l,z) := by
      subst l; subst z
      have hz : reduce (h j) (t s) (g.rot j) = 0 := by
        rw [rot]
        by_cases e : j = i
        · subst j; rw [step_self,reduce_step hlev]
        · rw [step_other e,map_zero]
      simp [hz]
    rw [← hj] -- put both sides at the image index
    exact (e.trans (aux _ _ (g.levelI j).symm (g.levelS s).symm hj hs)).symm
  obtain ⟨b,b₁,b₂⟩ := hb
  obtain ⟨s,s₁,s₂⟩ := ht
  exact ⟨(b,s),⟨b₁,s₁⟩,⟨b₂,s₂⟩⟩

variable [OrderTop D] [OrderTop R]
variable {d : Motion h t →* (D ≃o D)}

/-- The symmetry of the product follows from the marker side of the diagram
geometry alone. The joint support can depend on both proposed maps. -/
theorem MarkerGeometry.rotationTest (G : MarkerGeometry d)
    (large : LargeLevels t) (unbounded : ∀ n, ∃ i, n < h i)
    (r : Motion h t →* (R ≃o R)) (e : R ≃o DataPoset h t B)
    (commute : ∀ g c, e (r g c) = Motion.dataAction h t B g (e c))
    (N : Coordinates (system (Motion.combine r d))) :
    N.names.RotationTest ⊤ := by
  intro f a _
  obtain ⟨A,L,hA,hf⟩ := name_support _ (f false)
  obtain ⟨A',L',hA',hf'⟩ := name_support _ (f true)
  have hu := hA.union hA'
  obtain ⟨m,hm⟩ := hu.bounded
  let M : Set J := Sum.inr ⁻¹' (A ∪ A')
  have hM : #M ≤ ℵ₁ :=
    (Cardinal.mk_preimage_of_injective _ _ Sum.inr_injective).trans hu.small
  obtain ⟨q,hq,ha⟩ := G.cover M hM ⟨m,fun s hs => hm _ hs⟩ a.2
  obtain ⟨k,hk⟩ := G.bounded q
  let n := max m k
  obtain ⟨i,hi⟩ := unbounded n
  refine ⟨(a.1,q),⟨le_rfl,hq⟩,i,n,hi,?_⟩
  intro b x y _ p hp edge
  let V := G.labels q ∪ (G.labels p.2 ∪ usesMarkers (e p.1))
  have hv : #V ≤ ℵ₁ := Locality.small_union (G.small q) (Locality.small_union
    (G.small p.2) ((Cardinal.mk_le_aleph0_iff.mpr (countMarkers _)).trans
      (Cardinal.aleph0_le_aleph 1)))
  obtain ⟨π,hπ,fix,_,off⟩ := placePool t large id Function.injective_id
    (show G.labels q ⊆ V from Set.subset_union_left)
    (show G.labels q ⊆ V from Set.subset_union_left) hv hv 1 1
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
  have keep (s : J) (h : s ∈ V) (h' : π s ∈ V) : s ∈ G.labels q := by
    by_contra hn
    exact off s h hn hn h'
  let g : Motion h t := ⟨(Motion.high h t i n).rot, 1, π, fun _ => rfl, hπ⟩
  have rot : ∀ j, g.rot j = step h i n j := Motion.high_rot_apply h t i n
  have hg : g ∈ fixOn h t (A ∪ A') (L ∪ L') := by
    refine (mem_fixOn hu.subset).mpr ⟨?_,?_⟩
    · rintro (j|s) hj
      · rfl
      · exact congrArg Sum.inr (fix s (ha hj))
    · intro j hj
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi.not_ge ((hm _ (hu.subset hj)).trans (le_max_left _ _))
      rw [rot,step_other hji]
  rw [fixOn_union] at hg
  have hg' : g • f b = f b := by
    cases b
    · exact hf g hg.1
    · exact hf' g hg.2
  refine ⟨p,g,hp,edge,hg',N.names_rotate g i n rfl rot,?_⟩
  obtain ⟨w,hw,hw'⟩ := G.amalgamate p.2 q hp.2 g rfl fix
    (fun s hs hs' => keep s (.inr (.inl hs)) (.inr (.inl hs')))
  obtain ⟨z,hz,hz'⟩ := compat (e p.1) g i n rfl rot (by
    intro s hs hs'
    have hsq := keep s (.inr (.inr hs)) (.inr (.inr hs'))
    exact ⟨fix s hsq,(hk s hsq).trans (le_max_right _ _)⟩)
  rw [← commute] at hz'
  refine ⟨(e.symm z,w),⟨e.symm_apply_le.mpr hz,hw⟩,?_⟩
  rw [system_move]
  exact ⟨e.symm_apply_le.mpr hz',hw'⟩

end
end Halving.Forcing
