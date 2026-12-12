/- Paper reference: Halving-and-doubling.latex, §4.
Point names are hereditarily symmetric and their equality is tested by forcing. -/

import Halving.CyclesCovariance
import Halving.WitnessBasic

/-!
# Actual hereditarily symmetric names for the cyclic witness

A condition may specify an entry at a site and a marker. We use monotonicity,
transport, and the ability to prescribe a value at a fresh marker. No support
on a sequence of choices of origins is required. Membership and equality below
are the recursive forcing predicates on set-theoretic names.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Forcing

namespace Halving.Cycles

noncomputable section
universe u w

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ}
  {P : Type w} [PartialOrder P]

/-- Interface to the first factor of the forcing. All hypotheses are about
single labels and individual entries of a partial assignment. -/
structure Coordinates (S : SymmetricSystem.{u} P (Motion h t)) where
  label : I ⊕ J → S.Name
  label_move : ∀ (g : Motion h t) u, g • label u = label (Motion.labels g u)
  label_distinct : ∀ p u v, S.atomic.EqF p (label u) (label v) → u = v
  point_open : ∀ x : Point h, MulAction.stabilizer (Motion h t) x ∈ S.filter
  read : P → ∀ i s, Option (Entry h t i s)
  read_mono : ∀ ⦃q p⦄, q ≤ p → ∀ i s k, read p i s = some k → read q i s = some k
  read_move : ∀ g p i s, read (S.move g p) (g.permI i) (g.permS s) =
    (read p i s).map (fun k => change (congrArg₂ min (g.levelI i).symm (g.levelS s).symm) k +
      reduce _ _ (g.rot (g.permI i)))
  decide : ∀ p i s, ∃ q, q ≤ p ∧ ∃ k, read q i s = some k
  realize : ∀ p i (k : C (h i)), ∃ q, q ≤ p ∧ ∃ s, t s = h i ∧
    read q i s = some (reduce _ _ k)

namespace Coordinates

variable {S : SymmetricSystem.{u} P (Motion h t)} (D : Coordinates S)

/-- A condition has already entered the residue test for the indicated point. -/
def Hits (x : Point h) (s : J) (p : P) : Prop :=
  D.read p x.1 s = some (reduce _ _ x.2)

theorem hits_mono {x : Point h} {s : J} {p q : P} (hqp : q ≤ p) (hx : D.Hits x s p) :
    D.Hits x s q := D.read_mono hqp _ _ _ hx

theorem hits_move (g : Motion h t) (x : Point h) (s : J) (p : P) :
    D.Hits (g • x) (g.permS s) (S.move g p) ↔ D.Hits x s p := by
  rcases x with ⟨i, k⟩
  change D.read (S.move g p) (g.permI i) (g.permS s) =
    some (reduce _ _ (change (g.levelI i).symm k + g.rot (g.permI i))) ↔
    D.read p i s = some (reduce _ _ k)
  rw [D.read_move, map_add, reduce_change (g.levelI i).symm (g.levelS s).symm]
  cases D.read p i s <;> simp

/-- A pair occurs in the name for `Yᵢₖ` only at the matching height. -/
def MemberTest (x : Point h) (s : J) (p : P) : Prop := t s = h x.1 ∧ D.Hits x s p

theorem memberTest_move (g : Motion h t) (x : Point h) (s : J) (p : P) :
    D.MemberTest (g • x) (g.permS s) (S.move g p) ↔ D.MemberTest x s p := by
  change t (g.permS s) = h (g.permI x.1) ∧ _ ↔ _
  rw [g.levelS, g.levelI, D.hits_move]
  rfl

theorem permutesY (x : Point h) (g : Motion h t)
    (hg : g ∈ MulAction.stabilizer (Motion h t) x)
    (s : J) (p : P) (hsp : D.MemberTest x s p) :
    ∃ j, D.label (.inr j) = g • D.label (.inr s) ∧ D.MemberTest x j (S.move g p) := by
  refine ⟨g.permS s, (D.label_move g (.inr s)).symm, ?_⟩
  have he := (D.memberTest_move g x s p).mpr hsp
  rwa [MulAction.mem_stabilizer_iff.mp hg] at he

/-- The literal name collecting the appropriate marker labels. -/
def Yname (x : Point h) : S.Name :=
  S.collect (fun s => D.label (.inr s)) (D.MemberTest x)
    _ (D.point_open x) (D.permutesY x)

theorem smul_Yname (g : Motion h t) (x : Point h) : g • D.Yname x = D.Yname (g • x) := by
  apply SymmetricSystem.Name.ext
  exact S.collectRaw_move (fun s => D.label (.inr s)) (fun s => D.label (.inr s))
    (D.MemberTest x) (D.MemberTest (g • x)) g g.permS (fun s => D.label_move g (.inr s))
    (fun s p => (D.memberTest_move g x s p).symm)

theorem mem_Yname {x : Point h} {s : J} {p : P} (hs : D.MemberTest x s p) :
    S.atomic.MemF p (D.label (.inr s)) (D.Yname x) := by
  rw [Yname, S.mem_collect]
  exact fun q hq => ⟨q, le_rfl, s, p, hs, hq, S.atomic.eq_refl q _⟩

/-- A single fresh marker rules out the forced equality of two different
coordinates at the same site. -/
theorem Yname_distinct (p : P) (i : I) (k l : C (h i))
    (e : S.atomic.EqF p (D.Yname ⟨i, k⟩) (D.Yname ⟨i, l⟩)) : k = l := by
  obtain ⟨q, hq, s, hs, hk⟩ := D.realize p i k
  have hm := (S.atomic.mem_congr (S.atomic.eq_refl q (D.label (.inr s)))
    (S.atomic.eq_mono hq e)).mp (D.mem_Yname ⟨hs, hk⟩)
  rw [Yname, S.mem_collect] at hm
  obtain ⟨r, hr, j, a, ha, hra, he⟩ := hm q le_rfl
  obtain rfl : s = j := Sum.inr.inj (D.label_distinct r _ _ he)
  have ekl := (D.read_mono hr _ _ _ hk).symm.trans (D.hits_mono hra ha.2)
  exact reduce_injective hs.ge (Option.some.inj ekl)

variable [OrderTop P]

/-- The name of the ordered pair, as an element of the HS class. -/
def point (x : Point h) : S.Name := (D.label (.inl x.1)).opair (D.Yname x)

theorem smul_point (g : Motion h t) (x : Point h) : g • D.point x = D.point (g • x) := by
  rw [point, SymmetricSystem.Name.smul_opair, D.label_move, D.smul_Yname]
  rfl

theorem point_fixed (g : Motion h t) {i : I} (hi : g.permI i = i) (hr : g.rot i = 0)
    (k : C (h i)) : g • D.point ⟨i, k⟩ = D.point ⟨i, k⟩ := by
  rw [D.smul_point, (g.smul_mk_fixed i k).mpr ⟨hi, hr⟩]

theorem point_distinct (p : P) (x y : Point h) (e : S.atomic.EqF p (D.point x) (D.point y)) :
    x = y := by
  rcases x with ⟨i, k⟩
  rcases y with ⟨j, l⟩
  obtain ⟨e₁, e₂⟩ := S.eq_opair_iff.mp e
  obtain rfl : i = j := Sum.inl.inj (D.label_distinct p _ _ e₁)
  exact congrArg (Sigma.mk i) (D.Yname_distinct p i k l e₂)

theorem permutesCarrier (g : Motion h t) (_hg : g ∈ (⊤ : Subgroup (Motion h t)))
    (x : Point h) (_p : P) (_hx : True) :
    ∃ y, D.point y = g • D.point x ∧ True :=
  ⟨g • x, (D.smul_point g x).symm, trivial⟩

/-- The name of the carrier. Every coordinate occurs unconditionally. -/
def carrier : S.Name :=
  S.collect D.point (fun _ _ => True) ⊤ S.normal.1 D.permutesCarrier

theorem carrier_fixed (g : Motion h t) : g • D.carrier = D.carrier :=
  Subtype.ext (S.collectName_fixed D.point (fun _ _ => True)
    ⊤ D.permutesCarrier g (Subgroup.mem_top _))

theorem point_mem (p : P) (x : Point h) : S.atomic.MemF p (D.point x) D.carrier := by
  rw [carrier, S.mem_collect]
  exact fun q hq => ⟨q, le_rfl, x, p, trivial, hq, S.atomic.eq_refl q _⟩

theorem exhaustive (p : P) (y : S.Name) (hm : S.atomic.MemF p y D.carrier) :
    ∃ q, q ≤ p ∧ ∃ x, S.atomic.EqF q y (D.point x) := by
  rw [carrier, S.mem_collect] at hm
  obtain ⟨q, hq, x, _, _, _, he⟩ := hm p le_rfl
  exact ⟨q, hq, x, he⟩

/-- The external family of HS names used in the obstruction to two disjoint
internal embeddings. -/
def names : CycleNames S h where
  carrier := D.carrier
  point := D.point
  mem := D.point_mem
  distinct := D.point_distinct
  exhaustive := D.exhaustive

/-- Moving the marker labels off the old condition does not affect the
action on the point names. -/
theorem names_rotate (g : Motion h t) (i : I) (n : ℕ) (hg : g.permI = 1)
    (hr : ∀ j, g.rot j = step h i n j) (x : Point h) :
    g • D.names.point x = D.names.point (rotate (step h i n) x) := by
  have e : g • x = rotate (step h i n) x := by
    rcases x with ⟨j, k⟩
    suffices ∀ l : I, ∀ p : h j = h l, l = j →
        (⟨l, change p k + g.rot l⟩ : Point h) = ⟨j, k + step h i n j⟩ from
      this _ _ (congrArg (fun π : Equiv.Perm I => π j) hg)
    rintro _ p rfl
    rw [change_refl, hr]
  exact (D.smul_point g x).trans (congrArg D.point e)

theorem names_high (i : I) (n : ℕ) (x : Point h) :
    Motion.high h t i n • D.names.point x = D.names.point (rotate (step h i n) x) := by
  rw [← Motion.high_smul t]
  exact D.smul_point _ _

end Coordinates
end
end Halving.Cycles
