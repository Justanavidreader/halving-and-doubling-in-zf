/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Inserted copies retain tests on the unchanged axis and local stabilizer. -/

import Halving.LocalityCopy
import Halving.CopyingLocality
import Halving.OrbitsChart

/-!
# The local tests at an inserted copy

An order isomorphism to the cone lets the moved coordinate be written
first in either of the two cases. The list of representation tests
contains the old root and the unchanged axis through the marked diagram.
The tests of equality include the entire local stabilizer.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Copying

namespace Halving.Locality

noncomputable section
universe u v w z k

variable {I J B D : Type u} {h : I → ℕ} {t : J → ℕ}
  [PartialOrder D] {d : Motion h t →* (D ≃o D)}
  {U : Type v} {V : Type w} [PartialOrder U] [PartialOrder V]

/-- Reindex one concrete presentation by the two coordinate orders. -/
structure StageChart (G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ J))
    (U : Type v) (V : Type w) [PartialOrder U] [PartialOrder V] where
  F : GenericFilter (SumData h t B)
  base : D
  X : (system (Motion.sumProductAction B d)).Name
  α : Ordinal.{u}
  input : G.Local base X
  cone : G.InCone base
  φ : U × V ≃o Set.Iic base

namespace StageChart

variable {G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ J)}
  (C : StageChart G U V) {A : Type z}

abbrev names := (G.localNames C.F C.α C.input C.cone).reindex C.φ

abbrev pos (p : U × V) : D := (C.φ p).val

theorem mono : Monotone C.pos := fun _ _ h => C.φ.monotone h

theorem local_input (p : U × V) : G.Local (C.pos p) C.X :=
  G.local_mono (C.φ p).property C.input

theorem represented {p q : U × V} (hpq : p ≤ q) {σ} (ha : C.names.adm p σ) :
    q ∈ C.names.system.ideal p (C.names.name σ ha) ↔
      G.RepresentsAt C.F C.X C.α (C.pos p) (C.pos q) σ :=
  (C.names.system.descends_iff _ hpq).symm.trans (C.names.descends_name_iff σ ha hpq)

variable (S : Stage C.names.Rep A)

abbrev source := C.pos (S.r,S.h)

abbrev root := C.pos (S.p,S.h)

abbrev target (i : A) := C.pos (S.pos i,S.h)

/-- The old root and the unchanged coordinate. -/
def query : Option (Set.Icc S.h S.k) → U × V
  | none => (S.p,S.h)
  | some b => (S.r,b.val)

theorem query_above (z : Option (Set.Icc S.h S.k)) : (S.r,S.h) ≤ C.query S z := by
  cases z with
  | none => exact ⟨S.old,le_rfl⟩
  | some b => exact ⟨le_rfl,b.property.1⟩

/-- Conditions on the placements, independent of the chosen name. -/
structure Placements (g : A → Motion h t) : Prop where
  fix : ∀ i, g i ∈ G.root (C.root S)
  axis : ∀ i b, S.h ≤ b → b ≤ S.k →
    G.onD (g i) (C.pos (S.r,b)) = C.pos (S.pos i,b)
  overlap : ∀ i j, i ≠ j →
    G.labels (C.target S i) ∩ G.labels (C.target S j) ⊆ G.labels (C.root S)

variable {C S} {g : A → Motion h t}

theorem Placements.at_source (P : C.Placements S g) (i : A) :
    G.onD (g i) (C.source S) = C.target S i :=
  P.axis i S.h le_rfl S.hk

theorem Placements.independent (P : C.Placements S g) (a : SumData h t B) :
    Independent {c | G.endpts c ⊆ G.labels (C.root S)}
      (G.restrict a (C.root S)) (fun i => G.onR (g i) (G.restrict a (C.source S))) := by
  apply G.independent_copies
    (C.mono (show (S.r,S.h) ≤ (S.p,S.h) from ⟨S.old,le_rfl⟩)) g P.fix
  intro i j h
  rw [P.at_source i,P.at_source j]
  exact P.overlap i j h

variable (C S g) {H : AddSubgroup (Rotation h)} {K : Type k}
  [AddCommGroup K] [AddAction H (C.names.Rep (S.r,S.h))] [AddAction K S.Fibre]

/-- Equality of the local action and the spin on representatives.
There are no fixed-point assumptions in these two laws. -/
structure SpinLaws (R : S.Rotations H K) : Prop where
  source : ∀ (a : H) σ (ha : C.names.adm (S.r,S.h) σ), ∃ hb,
    a +ᵥ C.names.name σ ha = C.names.name (a.val +ᵥ σ) hb
  placed : ∀ i (a : H) σ (ha : C.names.adm (S.pos i,S.h) σ), ∃ hb,
    R.act i a (C.names.name σ ha) = C.names.name
      (Motion.reindex (g i).permI (g i).levelI a.val +ᵥ σ) hb

/-- What one occurrence of the restricted data tells us at a placement. -/
structure Reading (σ : (system (Motion.sumProductAction B d)).Name) (i : A) : Prop where
  adm : C.names.adm (S.pos i,S.h) (g i • σ)
  root : G.RepresentsAt C.F C.X C.α (C.source S) (C.root S) σ ↔
    G.RepresentsAt C.F C.X C.α (C.target S i) (C.root S) (g i • σ)
  axis : ∀ b, S.h ≤ b → b ≤ S.k →
    (G.RepresentsAt C.F C.X C.α (C.source S) (C.pos (S.r,b)) σ ↔
      G.RepresentsAt C.F C.X C.α (C.target S i) (C.pos (S.pos i,b)) (g i • σ))
  eq : ∀ a : Rotation h,
    C.names.eq (S.r,S.h) (a +ᵥ σ) σ ↔
      C.names.eq (S.pos i,S.h) (g i • (a +ᵥ σ)) (g i • σ)

variable {C S g} {R : S.Rotations H K}
  {σ : (system (Motion.sumProductAction B d)).Name} {i : A}

theorem Reading.tests (read : C.Reading S g σ i) (sys : S.sys = C.names.system)
    (act : C.SpinLaws S g R) {x : S.Fibre} (ha : C.names.adm (S.r,S.h) σ)
    (rep : x.val = C.names.name σ ha) :
    Stage.Tests R x i (C.names.name (g i • σ) read.adm) := by
  constructor
  · rw [rep,sys,C.represented (show (S.pos i,S.h) ≤ (S.p,S.h) from
      ⟨S.layout.at_root i,le_rfl⟩),C.represented
        (show (S.r,S.h) ≤ (S.p,S.h) from ⟨S.old,le_rfl⟩)]
    exact read.root.symm
  · intro b hb hk
    rw [rep,sys,C.represented (show (S.pos i,S.h) ≤ (S.pos i,b) from
      ⟨le_rfl,hb⟩),C.represented (show (S.r,S.h) ≤ (S.r,b) from ⟨le_rfl,hb⟩)]
    exact (read.axis b hb hk).symm
  · intro a
    obtain ⟨_,src⟩ := act.source a σ ha
    obtain ⟨_,dst⟩ := act.placed i a (g i • σ) read.adm
    rw [rep,src,dst,C.names.name_eq,C.names.name_eq]
    have eq := read.eq a.val
    rw [name_vadd,← mul_smul,Motion.mul_spin,mul_smul] at eq
    exact eq.symm

variable (C S)

/-- The query list used in the single-witness argument. -/
abbrev tests (σ : (system (Motion.sumProductAction B d)).Name) :=
  G.rotationTests C.X C.α (C.source S) σ (fun z => C.pos (C.query S z))

/-- The first-filter dense set for the actual list of answers. -/
def requests (σ : (system (Motion.sumProductAction B d)).Name) :=
  testSet (C.tests S σ) (observed (C.tests S σ) C.F)

variable {C S}

/-- One condition gives all tests at every successful placement.
The membership and equality witnesses can be at different conditions
prior to the simultaneous decision. -/
theorem Placements.readings (P : C.Placements S g) (hG : G.Equivariant)
    (hs : ∀ a : Rotation h, d (Motion.spin t a) (C.source S) = C.source S)
    (ha : C.names.adm (S.r,S.h) σ)
    (met : ∃ p : SumData h t B, p ∈ C.F ∧ p ∈ C.requests S σ) :
    ∃ p : SumData h t B, p ∈ C.F ∧
      ∀ i, G.onR (g i) (G.restrict p (C.source S)) ∈ C.F → C.Reading S g σ i := by
  obtain ⟨p,hp,rd⟩ := G.rotation_witness hG ha (C.local_input _)
    (fun z => C.mono (C.query_above S z)) (fun _ => C.local_input _) hs met
  refine ⟨p,hp,?_⟩
  intro i hi
  obtain ⟨had,rep,eq⟩ := rd (g i) C.F hi
  have hx : g i • C.X = C.X :=
    C.local_input (S.p,S.h) _ (P.fix i)
  change G.Admissible C.F _ C.α (G.onD (g i) (C.source S)) _ at had
  rw [hx,P.at_source i] at had
  refine ⟨had,?_,?_,?_⟩
  · have e : G.RepresentsAt C.F C.X C.α (C.source S) (C.root S) σ ↔
        G.RepresentsAt C.F (g i • C.X) C.α (G.onD (g i) (C.source S))
          (G.onD (g i) (C.root S)) (g i • σ) := rep none
    rwa [hx,P.at_source i,G.fixedD (P.fix i)] at e
  · intro b hb hk
    have e : G.RepresentsAt C.F C.X C.α (C.source S) (C.pos (S.r,b)) σ ↔
        G.RepresentsAt C.F (g i • C.X) C.α (G.onD (g i) (C.source S))
          (G.onD (g i) (C.pos (S.r,b))) (g i • σ) := rep (some ⟨b,hb,hk⟩)
    rwa [hx,P.at_source i,P.axis i b hb hk] at e
  · intro a
    have e := eq a
    rw [show G.onD (g i) (C.pos (S.r,S.h)) = C.target S i from P.at_source i] at e
    exact e

/-- The successful queries on the unchanged side are drawn from
the upper section of the original ideal. -/
theorem requests_dense (sys : S.sys = C.names.system) {x : S.Fibre}
    (ha : C.names.adm (S.r,S.h) σ) (rep : x.val = C.names.name σ ha)
    (small : {v | v ∈ S.ideal ∧ S.here ≤ v}.Countable) :
    Dense (C.requests S σ) := by
  classical
  apply G.rotationTests_dense
  let f (v : Set.Iic (S.q,S.k)) : Option (Set.Icc S.h S.k) :=
    if h : S.here ≤ v then some ⟨v.val.2,h.2,v.property.2⟩ else none
  apply ((small.image f).insert none).mono
  rintro (_ | b) h
  · exact Or.inl rfl
  · let z : Set.Iic (S.q,S.k) := ⟨(S.r,b.val),S.layout.rq,b.property.2⟩
    have hz : S.here ≤ z := ⟨le_rfl,b.property.1⟩
    have mem : z ∈ S.ideal := by
      rw [← x.property,S.mem_cone hz,rep,sys]
      exact (C.represented (show (S.r,S.h) ≤ (S.r,b.val) from ⟨le_rfl,b.property.1⟩) ha).mpr h
    exact Or.inr ⟨z,⟨mem,hz⟩,by simp only [f,dite_eq_left hz]; rfl⟩

variable (C S g)

/-- The dense-set requirements for one representative. Only the
specified requests and the countably indexed hit demands are used. -/
structure Requirements (σ : (system (Motion.sumProductAction B d)).Name) : Prop where
  query : Dense (C.requests S σ) → ∃ p : SumData h t B, p ∈ C.F ∧ p ∈ C.requests S σ
  copies : ∀ p : SumData h t B, p ∈ C.F → ∀ n,
    let T := hitSet (G.restrict p (C.root S))
      (fun i => G.onR (g i) (G.restrict p (C.source S))) n
    Dense T → ∃ e : SumData h t B, e ∈ C.F ∧ e ∈ T

variable {C S g}

/-- Passage from the concrete name tests to the copying witnesses.
The original condition is chosen by meeting one dense set. Independence
of the copies then follows only from their label overlaps. -/
theorem Placements.witnesses (P : C.Placements S g) (hG : G.Equivariant)
    (hs : ∀ a : Rotation h, d (Motion.spin t a) (C.source S) = C.source S)
    (sys : S.sys = C.names.system) (act : C.SpinLaws S g R) {x : S.Fibre}
    (ha : C.names.adm (S.r,S.h) σ) (rep : x.val = C.names.name σ ha)
    (small : {v | v ∈ S.ideal ∧ S.here ≤ v}.Countable)
    (req : C.Requirements S g σ) : Nonempty (Stage.Witnesses R C.F x) := by
  obtain ⟨p,hp,read⟩ := P.readings hG hs ha (req.query (requests_dense sys ha rep small))
  let root := G.restrict p (C.root S)
  let copies := fun i => G.onR (g i) (G.restrict p (C.source S))
  refine ⟨{
    rootCoords := {c | G.endpts c ⊆ G.labels (C.root S)}
    root := root
    copies := copies
    independent := P.independent p
    ground := Set.range (hitSet root copies)
    requirements := fun n => Set.mem_range_self n
    generic := ?_
    has_root := C.F.lower (le_cut _ _ _) hp
    test := fun i hi => ⟨_,(read i hi).tests sys act ha rep⟩ }⟩
  rintro _ ⟨n,rfl⟩
  exact req.copies p hp n

/-- The supply consumed by the common orbit calculation, with a
representative chosen from the actual local-name quotient. -/
theorem Placements.supply (P : C.Placements S g) (hG : G.Equivariant)
    (hs : ∀ a : Rotation h, d (Motion.spin t a) (C.source S) = C.source S)
    (sys : S.sys = C.names.system) (act : C.SpinLaws S g R) (x : S.Fibre)
    (small : {v | v ∈ S.ideal ∧ S.here ≤ v}.Countable)
    (req : ∀ σ, C.names.adm (S.r,S.h) σ → C.Requirements S g σ) :
    Nonempty (Stage.Supply.{v,w,z,u+1,u,k,u,0} R x) := by
  obtain ⟨σ,ha,e⟩ := C.names.exists_name x.val
  obtain ⟨W⟩ := P.witnesses hG hs sys act ha e.symm small (req σ ha)
  exact ⟨⟨_,_,C.F,W⟩⟩

end StageChart

end

end Halving.Locality
