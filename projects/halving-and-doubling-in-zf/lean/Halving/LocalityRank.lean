/- Paper reference: Halving-and-doubling.latex, §3.
Name rank follows the child relation and supports mixing of symmetric names. -/

import OAI.SetTheory.PartitionConsistency.Forcing.EquivariantMixing

/-!
# Name rank and mixing an orbit

Section 3 uses rank along the child relation. A condition's code does not
contribute to this rank. Mixing is performed in the full class of hereditarily
symmetric names of a set forcing system.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Halving.Locality

noncomputable section
universe u v w

variable {P : Type w} [Preorder P] {Γ : Type v} [Group Γ]
  {S : SymmetricSystem.{u} P Γ}

/-- Rank counts only first coordinates of entries, ignoring condition codes. -/
def nameRank : ZFSet.{u} → Ordinal.{u} :=
  child_wf.fix fun σ rec =>
    ⨆ e : Edges σ, Order.succ (rec e.val.1 ⟨e.val.2, e.property⟩)

theorem nameRank_eq (σ : ZFSet.{u}) :
    nameRank σ = ⨆ e : Edges σ, Order.succ (nameRank e.val.1) := by
  unfold nameRank
  rw [WellFounded.fix_eq]

theorem nameRank_le {σ : ZFSet.{u}} {a : Ordinal.{u}} :
    nameRank σ ≤ a ↔ ∀ τ, Child τ σ → nameRank τ < a := by
  rw [nameRank_eq, Ordinal.iSup_le_iff]
  constructor
  · rintro h τ ⟨p, hp⟩
    exact Order.succ_le_iff.mp (h ⟨(τ,p),hp⟩)
  · intro h e
    exact Order.succ_le_iff.mpr (h e.val.1 ⟨e.val.2,e.property⟩)

theorem nameRank_lt {τ σ : ZFSet.{u}} (h : Child τ σ) :
    nameRank τ < nameRank σ :=
  nameRank_le.mp le_rfl τ h

/-- Even a non-injective map on condition codes preserves name rank. -/
theorem nameRank_map (f : ZFSet.{u} → ZFSet.{u}) (σ : ZFSet.{u}) :
    nameRank (mapConditions f σ) = nameRank σ := by
  induction σ using child_wf.induction with
  | h σ ih =>
    apply le_antisymm <;> apply nameRank_le.mpr
    · rintro τ ⟨p, hp⟩
      obtain ⟨ν,c,he,rfl,rfl⟩ := edge_mapConditions_iff.mp hp
      rw [ih ν ⟨c,he⟩]
      exact nameRank_lt ⟨c,he⟩
    · rintro τ ⟨p, hp⟩
      rw [← ih τ ⟨p,hp⟩]
      exact nameRank_lt ⟨f p, edge_mapConditions_iff.mpr ⟨τ,p,hp,rfl,rfl⟩⟩

@[simp] theorem nameRank_smul (g : Γ) (σ : S.Name) :
    nameRank (g • σ).raw = nameRank σ.raw :=
  nameRank_map _ _

theorem nameRank_mix {ι : Type*} [Small.{u} ι] (f : ι → S.Name) (a : ι → P)
    (H : Subgroup Γ) (hH : H ∈ S.filter)
    (hperm : ∀ g ∈ H, ∀ i, ∃ j, f j = g • f i ∧ a j = S.move g (a i))
    {b : Ordinal.{u}} (hb : ∀ i, nameRank (f i).raw ≤ b) :
    nameRank (S.equivariantMix f a H hH hperm).raw ≤ b := by
  apply nameRank_le.mpr
  rintro τ ⟨c,hc⟩
  change ZFSet.pair τ c ∈ S.collectRaw
    (fun i : S.MixEntries f => (f i.1).child i.2.property) (S.mixTest f a) at hc
  obtain ⟨i,_,_,rfl,_⟩ := (S.edge_collectRaw _ _ _ _).mp hc
  exact (nameRank_lt (σ := (f i.1).raw) ⟨i.2.val.2,i.2.property⟩).trans_le (hb i.1)

@[simp] theorem move_one (S : SymmetricSystem.{u} P Γ) (p : P) :
    S.move 1 p = p := by
  apply S.code_injective
  rw [← S.actCode_code, S.action.actCode_one]

theorem move_mul (S : SymmetricSystem.{u} P Γ) (g h : Γ) (p : P) :
    S.move (g * h) p = S.move g (S.move h p) := by
  apply S.code_injective
  rw [← S.actCode_code, ← S.actCode_code, ← S.actCode_code, S.action.actCode_mul]

/-- The condition has a support in the specified filter. Applied only to
triggers with bounded levels, since a general Cohen condition may use
unbounded levels. -/
def OpenCondition (S : SymmetricSystem.{u} P Γ) (c : P) : Prop :=
  ∃ J ∈ S.filter, ∀ g ∈ J, S.move g c = c

/-- Every open subgroup can be enlarged on the left by the group K
while retaining an open subgroup containing K. K need not itself be open.
For a diagram root K fixes the root and has zero rotations there. -/
def RootSupport (S : SymmetricSystem.{u} P Γ) (K : Subgroup Γ) : Prop :=
  ∀ J ∈ S.filter, ∃ H ∈ S.filter, K ≤ H ∧ ∀ g ∈ H, ∃ k ∈ K, k⁻¹ * g ∈ J

/-- Agreement of all active translates. -/
def Coherent (K : Subgroup Γ) (σ : S.Name) (c : P) : Prop :=
  ∀ g ∈ K, ∀ h ∈ K, ∀ p, p ≤ S.move g c → p ≤ S.move h c →
    S.atomic.EqF p (g • σ) (h • σ)

/-- A coherent orbit admits a mixing name with the *same rank bound*.
Only the trigger needs a support. The full root-fixing group can prescribe
zero rotations on more than countably many indices. -/
theorem mix_orbit [Small.{u} Γ] {K : Subgroup Γ} {σ : S.Name} {c : P}
    (hK : RootSupport S K) (hc : OpenCondition S c) (hcoh : Coherent K σ c) :
    ∃ η : S.Name, (∀ g ∈ K, g • η = η) ∧ nameRank η.raw ≤ nameRank σ.raw ∧
      S.atomic.EqF c η σ := by
  obtain ⟨J,hJ,hJc⟩ := hc
  obtain ⟨H,hH,hKH,hg⟩ := hK (MulAction.stabilizer Γ σ.1 ⊓ J)
    (S.normal.2.2.1 _ _ σ.hs.symmetric hJ)
  have lift (g : Γ) (mem : g ∈ H) :
      ∃ k ∈ K, g • σ = k • σ ∧ S.move g c = S.move k c := by
    obtain ⟨k,hk,hkg⟩ := hg g mem
    have hname : (k⁻¹ * g) • σ = σ := Subtype.ext (MulAction.mem_stabilizer_iff.mp hkg.1)
    have hcond := hJc _ hkg.2
    refine ⟨k,hk,?_,?_⟩
    · simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (k • ·) hname
    · simpa only [← move_mul, mul_inv_cancel_left] using congrArg (S.move k) hcond
  let f (i : H) := i.val • σ
  let a (i : H) := S.move i.val c
  have perm : ∀ g ∈ H, ∀ i : H, ∃ j : H, f j = g • f i ∧ a j = S.move g (a i) :=
    fun g hg i => ⟨⟨g * i.val,H.mul_mem hg i.property⟩, mul_smul g i.val σ,
      move_mul S g i.val c⟩
  have coh : ∀ i j : H, ∀ p, p ≤ a i → p ≤ a j → S.atomic.EqF p (f i) (f j) := by
    intro i j p hi hj
    obtain ⟨k,hk,hname,hcond⟩ := lift i.val i.property
    obtain ⟨l,hl,hname',hcond'⟩ := lift j.val j.property
    unfold f
    rw [hname,hname']
    exact hcoh k hk l hl p (hi.trans_eq hcond) (hj.trans_eq hcond')
  refine ⟨S.equivariantMix f a H hH perm,
    fun g hg => S.equivariantMix_fixed f a H hH perm g (hKH hg),
    nameRank_mix _ _ _ _ _ (fun i => (nameRank_smul i.val σ).le), ?_⟩
  have he := S.eq_equivariantMix_at f a H hH perm coh (1 : H)
  change S.atomic.EqF (S.move 1 c) _ ((1 : Γ) • σ) at he
  rwa [move_one,one_smul] at he

end

end Halving.Locality
