/- Paper reference: Halving-and-doubling.latex, §8.
An alternative to starting in L. We code a list of ground reals in the bits
of one label. Countable conditions leave uncountably many blocks free, and
fixing just this label supports the entire list. -/

import Halving.CHBlocks
import Halving.Prepared

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Cycles.Example Halving.Model

namespace Halving.CH
noncomputable section

/-- A single marker is enough. The chosen label is fixed by its support. -/
def anchor : Label ⊕ Label := .inr marker

/-- Blocks of natural-number length in the bits belonging to the label. -/
def position (u : Index × Digit) : SumCoord Label Label Bit := .inl (anchor,block u)

theorem position_inj : Function.Injective position := by
  intro x y h
  exact block.injective (congrArg Prod.snd (Sum.inl.inj h))

theorem fresh (p : Model.Data) : ∃ a : Index, ∀ n : Digit, p.val (position (a,n)) = none := by
  let _ := index_large
  have small := (p.countable_dom.preimage position_inj).image Prod.fst
  obtain ⟨a,ha⟩ := (Set.ne_univ_iff_exists_notMem _).mp (fun h =>
    Set.not_countable_univ (α := Index) (h ▸ small))
  exact ⟨a,fun n => Classical.byContradiction fun hn => ha ⟨(a,n),hn,rfl⟩⟩

/-- One stronger condition records all the answers on a fresh block. -/
theorem write_block (p : Model.Data) (u : Digit → Bool) :
    ∃ q ≤ p, ∃ a : Index, ∀ n : Digit, q.val (position (a,n)) = some (u n) := by
  classical
  let _ := digit_small
  obtain ⟨a,ha⟩ := fresh p
  let i := fun n : Digit => position (a,n)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd (position_inj h)
  let v : ∀ j, Option (SumVal Model.level Model.level Bit j) :=
    fun j => if h : j ∈ Set.range i then h.choose_spec ▸
        (some (u h.choose) : Option (SumVal Model.level Model.level Bit (i h.choose)))
      else p.val j
  have hit (n : Digit) : v (i n) = some (u n) := by
    have hm : i n ∈ Set.range i := ⟨n,rfl⟩
    simp only [v,dite_eq_left hm]
    have aux (m : Digit) (he : i m = i n) :
        (he ▸ (some (u m) : Option (SumVal Model.level Model.level Bit (i m))) :
          Option (SumVal Model.level Model.level Bit (i n))) = some (u n) := by
      obtain rfl := hi he
      rfl
    exact aux _ hm.choose_spec
  have support : {j | v j ≠ none}.Countable := by
    apply ((Set.countable_range i).union p.countable_dom).mono
    intro j hj
    by_cases h : j ∈ Set.range i
    · exact .inl h
    · exact .inr (by simpa only [v,dite_eq_right h,Set.mem_ofPred_eq] using hj)
  refine ⟨⟨v,support⟩,?_,a,hit⟩
  intro j b hb
  have hn : j ∉ Set.range i := by
    rintro ⟨n,rfl⟩
    cases (ha n).symm.trans hb
  exact (show v j = p.val j from dite_eq_right hn).trans hb

namespace Enumeration

variable (A : Model.Diagrams)

abbrev chk (x : ZFSet.{0}) : A.model.Name := SymmetricSystem.Name.check x

def entry (u : Index × Digit) : A.model.Name :=
  (chk A u.1.val).opair (chk A u.2.val)

def read (u : Index × Digit) (p : A.Conditions) : Prop :=
  p.1.val (position u) = some true

def support := fixOn Model.level Model.level {anchor} ∅

theorem small : support ∈ A.model.filter := by
  refine ⟨{anchor},∅,⟨?_,⟨Support.level Model.level Model.level anchor,?_⟩,
    Set.countable_empty,Set.empty_subset _⟩,le_rfl⟩
  · rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.le.trans Cardinal.aleph0_le_continuum
  · rintro _ rfl
    exact le_rfl

theorem equivariant (g : Motion Model.level Model.level) (hg : g ∈ support)
    (u : Index × Digit) (p : A.Conditions) (hp : read A u p) :
    ∃ v, entry A v = g • entry A u ∧ read A v (A.model.move g p) := by
  refine ⟨u, by simp [entry,chk], ?_⟩
  have he := g.sumAction_bit p.1 anchor (block u)
  rw [hg.1 anchor rfl] at he
  unfold read
  rw [show A.model.move g p = A.action g p from system_move _ _ _]
  exact he.trans hp

def listName : A.model.Name :=
  A.model.collect (entry A) (read A) support (small A) (equivariant A)

theorem app_of_true (p : A.Conditions) (a : Index) (n : Digit)
    (h : p.1.val (position (a,n)) = some true) :
    A.model.App p (listName A) (chk A a.val) (chk A n.val) := by
  rw [A.model.app_iff_mem_opair,listName,A.model.mem_collect]
  exact fun q hq => ⟨q,le_rfl,(a,n),p,h,hq,A.model.atomic.eq_refl _ _⟩

theorem no_app_of_false (p : A.Conditions) (a : Index) (n : Digit)
    (h : p.1.val (position (a,n)) = some false) :
    ¬ A.model.App p (listName A) (chk A a.val) (chk A n.val) := by
  rw [A.model.app_iff_mem_opair,listName,A.model.mem_collect]
  intro happ
  obtain ⟨r,hr,⟨b,m⟩,c,hc,hrc,eq⟩ := happ p le_rfl
  obtain ⟨ea,en⟩ := A.model.eq_opair_iff.mp eq
  obtain rfl : a = b := Subtype.ext ((A.model.eq_check_iff _ _ r).mp ea)
  obtain rfl : n = m := Subtype.ext ((A.model.eq_check_iff _ _ r).mp en)
  have ht : r.1.val (position (a,n)) = some true := hrc.1 _ _ hc
  have hf : r.1.val (position (a,n)) = some false := hr.1 _ _ h
  exact Bool.noConfusion (Option.some.inj (ht.symm.trans hf))

end Enumeration
end
end Halving.CH
