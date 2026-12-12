/- Paper reference: Halving-and-doubling.latex, §8 and Lemma 3.
A supporting diagram reduces countably many membership decisions to the first forcing. -/

import Halving.Model

open OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles.Example Halving.Diagrams.Levels Halving.Locality Halving.Support

namespace Halving.Model.Diagrams

variable (A : Diagrams)

/-- Every HS subset of a checked countable set is densely equal to a checked subset. -/
theorem no_new_subsets_of_countable {a : ZFSet} [Countable {z : ZFSet // z ∈ a}]
    {p : A.Conditions} {X : A.model.Name} (hX : A.model.SubsetF p X (.check a)) :
    ∃ q ≤ p, ∃ x : ZFSet, x ⊆ a ∧ A.model.atomic.EqF q X (.check x) := by
  classical
  obtain ⟨r,hr,hloc⟩ :=
    A.C.localGeometry_dense Bit A.small A.laws.merges pools pools A.many X p.2
  let member (z : ZFSet) (q : A.Conditions) := A.model.atomic.MemF q (.check z) X
  let test (z : {z : ZFSet // z ∈ a}) (e : SumData level level Bit) :=
    member z.val (e,r) ∨ refutes (member z.val) (e,r)
  have mono (z) {d e : SumData level level Bit} (he : e ≤ d) : test z d → test z e := by
    have hle : ((e,r) : A.Conditions) ≤ (d,r) := ⟨he,le_rfl⟩
    rintro (ht | ht)
    · exact Or.inl (A.model.atomic.mem_mono hle ht)
    · exact Or.inr fun w hw => ht w (hw.trans hle)
  have dense (z) (d : SumData level level Bit) : ∃ e ≤ d, test z e := by
    have hcheck : A.geometry.Local r (.check z.val) :=
      fun g _ => SymmetricSystem.Name.smul_check A.model g z.val
    obtain ⟨e,he,ht⟩ := A.geometry.dense_deciding (A.geometry.stable_mem hcheck hloc) d
    have hle : ((e,r) : A.Conditions) ≤ A.geometry.trigger e r := ⟨le_cut _ _ _,le_rfl⟩
    exact ⟨e,he,ht.elim (fun h => Or.inl (A.model.atomic.mem_mono hle h))
      (fun h => Or.inr fun w hw => h w (hw.trans hle))⟩
  -- Each test is dense on the fixed diagram, so a single data condition decides them all.
  obtain ⟨e,he,htests⟩ := Halving.Copying.testSet_dense test mono Set.countable_univ p.1
  have decide (z) : test z e := by
    rcases htests with h | ⟨w,_,hn⟩ | ⟨w,hn,_⟩
    · exact h.1 z (Set.mem_univ z)
    · obtain ⟨d,hd,ht⟩ := dense w e
      exact (hn d hd ht).elim
    · exact (hn (Set.mem_univ w)).elim
  let q : A.Conditions := (e,r)
  have hqp : q ≤ p := ⟨he,hr⟩
  let x := ZFSet.sep (fun z => member z q) a
  refine ⟨q,hqp,x,(fun _ hz => (ZFSet.mem_sep.mp hz).1),A.model.eq_of_same_members ?_⟩
  intro ν u hu
  constructor
  · intro hν
    apply (A.model.mem_check x ν u).mpr
    intro v hv
    obtain ⟨w,hw,z,hz,heq⟩ :=
      (A.model.mem_check a ν u).mp (hX ν u (hu.trans hqp) hν) v hv
    have hwu : w ≤ u := hw.trans hv
    have hmem : member z w := (A.model.atomic.mem_congr heq (A.model.atomic.eq_refl w X)).mp
      (A.model.atomic.mem_mono hwu hν)
    have hm : member z q :=
      (decide ⟨z,hz⟩).resolve_right (fun hn => hn w (hwu.trans hu) hmem)
    exact ⟨w,hw,z,ZFSet.mem_sep.mpr ⟨hz,hm⟩,heq⟩
  · intro hν
    apply A.model.atomic_regular.2 u ν X
    intro v hv
    obtain ⟨w,hw,z,hz,heq⟩ := (A.model.mem_check x ν u).mp hν v hv
    have hmem : member z q := (ZFSet.mem_sep.mp hz).2
    exact ⟨w,hw,(A.model.atomic.mem_congr heq (A.model.atomic.eq_refl w X)).mpr
      (A.model.atomic.mem_mono (hw.trans (hv.trans hu)) hmem)⟩

/-- The symmetric model adds no subsets of `ω`. -/
theorem no_new_reals {p : A.Conditions} {X : A.model.Name}
    (hX : A.model.SubsetF p X (.check ZFSet.omega)) :
    ∃ q ≤ p, ∃ x : ZFSet, x ⊆ ZFSet.omega ∧ A.model.atomic.EqF q X (.check x) := by
  let f (n : ℕ) : {z : ZFSet // z ∈ ZFSet.omega} :=
    ⟨ZFSet.mk (PSet.ofNat n), PSet.func_mem PSet.omega ⟨n⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨z,hz⟩
    induction z using Quotient.inductionOn with
    | _ z =>
      obtain ⟨⟨n⟩,hn⟩ := hz
      exact ⟨n,Subtype.ext (ZFSet.sound hn.symm)⟩
  let _ := hf.countable
  exact A.no_new_subsets_of_countable hX

end Halving.Model.Diagrams
