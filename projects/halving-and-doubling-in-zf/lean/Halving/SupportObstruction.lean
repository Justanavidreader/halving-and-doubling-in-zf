/- Paper reference: Halving-and-doubling.latex, §7.2.
This auxiliary theorem rules out simultaneous ground-filter tests, not the argument inside
the forcing extension. -/

import Halving.SupportMix
import Halving.AssemblyOrbits
import Halving.Infinity
import Halving.LocalityConcrete

open scoped Cardinal

/-!
# Why matching every local quotient over actual filters is too strong

This limits the assembly hypothesis concerning a family of actual
first-coordinate filters in the ambient universe. A positive test must
persist on a neighbourhood of the filter. Mixing its endpoints according
to a fresh two-valued test produces a local name with no possible
persistent orientation.

The argument does not address a table interpreted in a forcing extension,
where the ground names are already fixed before the filter is introduced.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving

private theorem LocalNames.no_chain {D N : Type*} [PartialOrder D]
    (A : LocalNames D N) (R : A.system.Table) (valid : ∀ I, IsOrientedMatching (R I))
    {r : D} {x y z w : N} (hxy : A.test R r x y) (hzw : A.test R r z w)
    (hyz : A.eq r y z) : False := by
  obtain ⟨hx,hy,h₁⟩ := hxy
  obtain ⟨hz,hw,h₂⟩ := hzw
  rw [← (A.name_eq hy hz).mpr hyz] at h₂
  have hm := A.system.assembled_matching R valid r
  have he := (hm.unique (A.name y hy)).unique (Or.inr h₁) (Or.inl h₂)
  rw [← he] at h₂
  exact hm.asymm h₁ h₂

namespace Forcing

open Halving.Locality Halving.Support

noncomputable section
universe u v w
variable {I J B D : Type u} {h : I → ℕ} {t : J → ℕ}
  [PartialOrder D] [OrderTop D] [Uncountable B]
  {d : Motion h t →* (D ≃o D)}
  {G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ J)}
  {base : D} {X : (system (Motion.sumProductAction B d)).Name}
  {p : SumData h t B}

local notation "M" => system (Motion.sumProductAction B d)

namespace LocalTables

variable (A : LocalTables G base X)

/-- Any one oriented test through p precludes a persistent table as
soon as the local root fixes at least one label. -/
theorem no_edge_through (through : A.Through p)
    (i : A.Index) (hp : p ∈ A.filter i) (r : Set.Iic base)
    {l : I ⊕ J} (hr : ∀ g ∈ G.root r.val, g.labels l = l)
    {x y : (M).Name} (hxy : A.test i r x y) : False := by
  obtain ⟨test⟩ := Split.exists_test (A.filter i) l
  let f (s : Bool) := if s then y else x
  have hf (s) : G.Admissible (A.filter i) X (nameRank X.raw) r.val (f s) := by
    obtain ⟨hx,hy,_⟩ := hxy
    cases s
    · exact hx
    · exact hy
  obtain ⟨z,hz,hmix⟩ := Split.mix_members test hr f hf
  obtain ⟨e,he,hedge⟩ := A.witness i r x y hxy
  have conflict : ∀ u v : (M).Name, A.test i r u v → ∀ s : Bool,
      ∃ j : A.Index, A.test j r x y ∧ A.test j r u v ∧ (A.names j).eq r z (f s) := by
    intro u v huv s
    obtain ⟨k,hk,hother⟩ := A.witness i r u v huv
    obtain ⟨m,hmem,hmp,hme⟩ := (A.filter i).directed _ hp _ he
    obtain ⟨n,hn,hnm,hnk⟩ := (A.filter i).directed _ hmem _ hk
    obtain ⟨q,hq,hqeq⟩ := hmix n hn s
    have hqm : q ≤ OrderDual.ofDual m := hq.trans hnm
    obtain ⟨j,hj⟩ := through q (hqm.trans hmp)
    exact ⟨j, hedge j ((A.filter j).lower (hqm.trans hme) hj),
      hother j ((A.filter j).lower (hq.trans hnk) hj), q, hj, hqeq⟩
  obtain ⟨w,_,hzw|hwz⟩ := (A.names i).test_cover (A.table i) (A.valid i)
    (r := r) (x := z) hz
  · obtain ⟨j,txy,tzw,heq⟩ := conflict z w hzw true
    exact (A.names j).no_chain (A.table j) (A.valid j) txy tzw
      ((A.names j).equiv r |>.symm heq)
  · obtain ⟨j,txy,twz,heq⟩ := conflict w z hwz false
    exact (A.names j).no_chain (A.table j) (A.valid j) twz txy heq

theorem no_member_through (through : A.Through p)
    (i : A.Index) (hp : p ∈ A.filter i) (r : Set.Iic base)
    {l : I ⊕ J} (hr : ∀ g ∈ G.root r.val, g.labels l = l)
    (hne : Nonempty ((A.names i).Rep r)) : False := by
  obtain ⟨x⟩ := hne
  obtain ⟨z,hz,_⟩ := (A.names i).exists_name x
  obtain ⟨w,_,he|he⟩ := (A.names i).test_cover (A.table i) (A.valid i) hz
  · exact A.no_edge_through through i hp r hr he
  · exact A.no_edge_through through i hp r hr he

end LocalTables

variable {N : Type v} [AddAction (Rotation h) N]

/-- An actual family of orbit tables has to include an infinite local
set at its base. Hence the obstruction already applies there or at any
stronger diagram fixing a label. -/
theorem OrbitFamilies.not_through (A : OrbitFamilies.{u,v,w} G base X h N)
    (r : Set.Iic base) {l : I ⊕ J} (hr : ∀ g ∈ G.root r.val, g.labels l = l) :
    ¬ A.Through p := by
  intro through
  obtain ⟨i,hp⟩ := through p le_rfl
  have hx : Infinite ((A.tables.names i).Rep ⊤) := (A.inputs i).infinite
  let x : (A.tables.names i).Rep ⊤ := Classical.choice (Infinite.nonempty _)
  exact A.tables.no_member_through through i hp r hr
    ⟨(A.tables.names i).incl (show r ≤ ⊤ from le_top) x⟩


omit [Uncountable B] in
/-- Every condition forces the checked range of a sequence of distinct
ground ordinals to be infinite. This provides an input independent of
the choice or even the existence of a particular cycle witness. -/
private theorem has_checked_infinite (p : SumData h t B × D) :
    ∃ X : (M).Name, (M).Forces ![X] p infiniteSet := by
  let f (n : ℕ) := posetCode (ULift.{u} ℕ) (ULift.up n)
  refine ⟨SymmetricSystem.Name.check (ZFSet.range f),
    forces_infiniteSet_of_seq _ (fun n => SymmetricSystem.Name.check (f n))
      (fun n => (M).check_mem_of_mem (ZFSet.mem_range.mpr ⟨n,rfl⟩) p) ?_⟩
  intro q _ i j he
  have eq := ((M).eq_check_iff (f i) (f j) q).mp he
  exact congrArg ULift.down (posetCode_injective _ eq)

/-- Whenever a stronger diagram can retain even one label, the actual
uniform-filter hypothesis is false for the product action. -/
theorem not_hasOrbitFamilies
    (fixes : ∀ b : D, ∃ r ≤ b, ∃ l : I ⊕ J, ∀ g ∈ G.root r, g.labels l = l)
    (p : SumData h t B × D) :
    ¬ HasOrbitFamilies.{u,v,w} G p h N := by
  intro H
  obtain ⟨X,hX⟩ := has_checked_infinite (d := d) p
  obtain ⟨r,_,A,hA⟩ := H X p le_rfl hX
  obtain ⟨s,hs,l,hl⟩ := fixes r.2
  exact A.not_through ⟨s,hs⟩ hl hA


/-- In particular this applies to the concrete root stabilizers with
the usual bounded label-enlargement property. -/
theorem not_hasOrbitFamilies_of_cover
    (fixes : ∀ r, G.root r = Fix h t (G.labels r))
    (cover : ∀ A : Set (I ⊕ J), Cardinal.mk A ≤ Cardinal.aleph 1 →
      (∃ n, ∀ l ∈ A, level h t l ≤ n) → ∀ b : D, ∃ r ≤ b, A ⊆ G.labels r)
    (l : I ⊕ J) (p : SumData h t B × D) :
    ¬ HasOrbitFamilies.{u,v,w} G p h N := by
  apply not_hasOrbitFamilies
  intro b
  obtain ⟨r,hr,hk⟩ := cover {l}
    (by rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph _))
    ⟨level h t l, by rintro _ rfl; exact le_rfl⟩ b
  refine ⟨r,hr,l,?_⟩
  intro g hg
  rw [fixes] at hg
  exact hg.1 l (hk rfl)

end
end Forcing

namespace Diagrams.Levels

open Halving.Forcing Halving.Support
universe u v w

/-- Specialization to the labelled diagram product. This rules out only
the actual-filter sufficient hypothesis, even when the diagrams have all
the further combinatorial properties of the paper. -/
theorem localGeometry_not_hasOrbitFamilies
    {I J : Type u} {h : I → ℕ} {t : J → ℕ}
    (C : Levels.{u}) (B : Type u) [Uncountable B]
    (sm : C.SmallArrows 𝔠) (m : C.HasMergers) (many : C.ManyArrows 𝔠)
    (hi : Supplies h) (hj : Supplies t)
    (p : SumData h t B × C.Pair h t) (N : Type v) [AddAction (Rotation h) N] :
    ¬ HasOrbitFamilies.{u,v,w} (C.localGeometry B sm m hi hj) p h N := by
  have hp : 0 < Cardinal.mk {i : I // h i = 0} := Cardinal.continuum_pos.trans (hi 0)
  obtain ⟨i⟩ := Cardinal.mk_ne_zero_iff.mp hp.ne'
  exact not_hasOrbitFamilies_of_cover (fun _ => rfl)
    (fun A hA => cover sm many m hi hj A (hA.trans Cardinal.aleph_one_le_continuum))
    (.inl i.val) p

end Diagrams.Levels
end Halving
