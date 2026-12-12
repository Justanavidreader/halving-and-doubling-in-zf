/- Paper reference: Halving-and-doubling.latex, §8.
The formal construction does not assume CH in its metatheory. The first
forcing has a subset of ω₁ attached to each label. Reading one such subset
in countable blocks lists every ground real, and the local decision argument
shows that these exhaust the reals of the symmetric model. -/

import Halving.CHEnumeration
import Halving.CHReals
import Halving.CHOrdinals
import Halving.Separation

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Halving.CH.Enumeration

noncomputable section
variable (A : Model.Diagrams)

open Classical in
def bit (x : ZFSet.{0}) (n : Digit) : Bool := decide (n.val ∈ x)

theorem bit_true (x : ZFSet.{0}) (n : Digit) :
    bit x n = true ↔ n.val ∈ x := by classical simp [bit]

/-- A certificate for one section of the relation, valid at all
stronger conditions and for arbitrary names of natural numbers. -/
theorem section_spec {X : A.model.Name} {x : ZFSet.{0}} {p : A.Conditions}
    (eq : A.model.atomic.EqF p X (chk A x)) {a : Index}
    (w : ∀ n : Digit, p.1.val (position (a,n)) = some (bit x n))
    (q : A.Conditions) (hq : q ≤ p) (ν : A.model.Name)
    (hν : A.model.atomic.MemF q ν (chk A ZFSet.omega)) :
    A.model.atomic.MemF q ν X ↔ A.model.App q (listName A) (chk A a.val) ν := by
  constructor
  · intro hx
    apply A.model.atomic.forceFormula_of_dense A.model.atomic_regular
    intro r hr
    obtain ⟨s,hs,n,hn,en⟩ := (A.model.mem_check _ ν q).mp hν r hr
    let i : Digit := ⟨n,hn⟩
    have mem := (A.model.atomic.mem_congr en
      (A.model.atomic.eq_mono (hs.trans (hr.trans hq)) eq)).mp
      (A.model.atomic.mem_mono (hs.trans hr) hx)
    have hbit : bit x i = true := (bit_true x i).mpr ((A.model.mem_check_check n x s).mp mem)
    have hit := w i
    rw [hbit] at hit
    have happ := A.model.app_mono (hs.trans (hr.trans hq)) (app_of_true A p a i hit)
    exact ⟨s,hs,(A.model.app_congr (A.model.atomic.eq_refl _ _)
      (A.model.atomic.eq_refl _ _) en).mpr happ⟩
  · intro hx
    apply A.model.atomic_regular.2
    intro r hr
    obtain ⟨s,hs,n,hn,en⟩ := (A.model.mem_check _ ν q).mp hν r hr
    let i : Digit := ⟨n,hn⟩
    have happ := (A.model.app_congr (A.model.atomic.eq_refl _ _)
      (A.model.atomic.eq_refl _ _) en).mp (A.model.app_mono (hs.trans hr) hx)
    have sp := hs.trans (hr.trans hq)
    have hbit : bit x i = true := by
      cases hb : bit x i with
      | true => rfl
      | false =>
        have hit := w i
        rw [hb] at hit
        exact (no_app_of_false A s a i (sp.1 _ _ hit) happ).elim
    have hn' : n ∈ x := (bit_true x i).mp hbit
    exact ⟨s,hs,(A.model.atomic.mem_congr en
      (A.model.atomic.eq_mono sp eq)).mpr (A.model.check_mem_of_mem hn' _)⟩

/-- For a given proposed subset of ω there is densely a checked index
whose section is exactly that subset. -/
theorem all_reals (p : A.Conditions) :
    A.model.Forces ![chk A ZFSet.omega,chk A omegaOne,listName A] p coversReals := by
  simp only [SymmetricSystem.Forces,coversReals,
    A.model.atomic.forceFormula_all A.model.atomic_regular,
    A.model.atomic.forceFormula_imp A.model.atomic_regular, Formula.iff,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,A.model.forces_subset,A.model.forces_edge]
  intro X q hq hX r hr
  obtain ⟨s,hs,x,_,he⟩ := A.no_new_reals (A.model.subset_mono hr hX)
  obtain ⟨d,hd,a,write⟩ := write_block s.1 (bit x)
  let u : A.Conditions := (d,s.2)
  have hu : u ≤ s := ⟨hd,le_rfl⟩
  refine ⟨u,hu.trans hs,chk A a.val,A.model.check_mem_of_mem a.property u,?_⟩
  intro ν v hv hvn
  have sec (w : A.Conditions) (hw : w ≤ v) :=
    section_spec A (A.model.atomic.eq_mono hu he) (a := a) write w
      (hw.trans hv) ν (A.model.atomic.mem_mono hw hvn)
  exact ⟨fun w hw => (sec w hw).mp,fun w hw => (sec w hw).mpr⟩

theorem forces_CH (p : A.Conditions) :
    A.model.Forces Fin.elim0 p continuumHypothesis := by
  rw [SymmetricSystem.Forces,continuumHypothesis,A.model.atomic.forceFormula_ex]
  intro q hq
  let N := chk A ZFSet.omega
  let W := chk A omegaOne
  refine ⟨q,le_rfl,N,?_⟩
  have e : Fin.snoc (Fin.elim0 : Fin 0 → A.model.Name) N = ![N] := by
    funext i; fin_cases i; rfl
  rw [e,ForcingQuotient.AtomicData.forceFormula_conj,A.model.atomic.forceFormula_ex]
  refine ⟨forces_omegaObject A.model q,?_⟩
  intro s hs
  refine ⟨s,le_rfl,W,?_⟩
  have e' : Fin.snoc ![N] W = ![N,W] := by funext i; fin_cases i <;> rfl
  rw [e',ForcingQuotient.AtomicData.forceFormula_conj,A.model.atomic.forceFormula_ex]
  refine ⟨forces_smallOrdinal A.model s,?_⟩
  intro t ht
  refine ⟨t,le_rfl,listName A,?_⟩
  have e'' : Fin.snoc ![N,W] (listName A) = ![N,W,listName A] := by
    funext i; fin_cases i <;> rfl
  rw [e'']
  exact all_reals A t

end
end Halving.CH.Enumeration

namespace Halving.Model

theorem Diagrams.forces_full (A : Diagrams) :
    ∀ φ ∈ fullTheory, A.model.Forces Fin.elim0 ⊤ φ := by
  rintro φ (hφ | rfl)
  · exact A.forces_separation φ hφ
  · exact CH.Enumeration.forces_CH A ⊤

/-- Syntactic consistency of ZF + CH + universal halving + failure of
universal doubling, in the metatheory of Lean. -/
theorem full_consistency : Consistent fullTheory := by
  obtain ⟨A⟩ := exists_diagrams
  exact A.model.consistent_of_forces ⊤ A.forces_full

end Halving.Model
