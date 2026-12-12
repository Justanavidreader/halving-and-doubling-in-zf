/- Paper reference: Halving-and-doubling.latex, §7.
A local name system and reference chain give a presentation of the canonical fibre. -/

import Halving.CodesFibre

/-!
# Coding the canonical ideal fibre of a local name system

This constructs a `Presentation` from the local names, a reference chain
at the minimum marker level, and the label and table parameters. The
rotation group acts on the canonical fibre by the action just proved.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v g d w

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}
variable {G : Type g} [Group G] {D : Type d} [PartialOrder D]
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
variable {L : Set I} {m : ℕ} {R : Layout h t L G D}
variable {A : LocalNames D (system r).Name} {B : Set D}

/-- A fixed representative and a cofinal sequence at constant marker level. -/
structure Reference (R : Layout h t L G D) (m : ℕ) where
  ideal : Set D
  chain : CofinalChain ideal
  height : ∀ j, t (R.root (chain.seq j)).2 = m

/-- Push a finite rotation through a pure placement. -/
theorem push_name (p : Motion h t) (g : Rotation h) (a : (system r).Name) :
    p • (g +ᵥ a) = Motion.reindex p.permI p.levelI g +ᵥ (p • a) := by
  rw [name_vadd r, name_vadd r, ← mul_smul, Motion.mul_spin, mul_smul]

namespace Reference

variable (c : Reference R m)

/-- The allowed sites on the *reference* side of the placement. -/
def W (j : ℕ) := R.available (c.chain.seq j)

theorem low_placed (p : G) (j : ℕ) : R.low m (R.act p (c.chain.seq j)) :=
  (R.low_move _ _).mpr (c.height j).le

theorem base (p : R.Place c.ideal B) : ∃ d ∈ B, R.low m d :=
  ⟨_, (p.property _).mpr (c.chain.seq_mem 0), c.low_placed p.val 0⟩

/-- Pull back the table, then read the column of the marker root. -/
def column (f : Table h t) (p : G) (j : ℕ) : Vector h m := fun i =>
  change (congrArg (min (h i)) (c.height j))
    (moveTable (R.perm p)⁻¹ f i (R.root (c.chain.seq j)).2)

theorem same_column (f : Table h t) {p k : G} {j : ℕ}
    (eq : R.act p (c.chain.seq j) = R.act k (c.chain.seq j)) :
    ∀ i ∈ c.W j, c.column f p j i = c.column f k j i := by
  intro i hi
  have agree := (R.agree _ _ _).mp eq
  have e1 : (R.perm p).permI i = (R.perm k).permI i := Sum.inl.inj (agree _ hi.1)
  have e2 : (R.perm p).permS (R.root (c.chain.seq j)).2 =
      (R.perm k).permS (R.root (c.chain.seq j)).2 :=
    Sum.inr.inj (agree _ (R.root_mem _))
  exact congrArg _ (pull_entry (R.pure p) (R.pure k) e1 e2 f)

/-- The same rotation acts on the pulled-back name and adds its reduction
to this column. -/
theorem column_shift (f : Table h t) (k p : G) (g : Rotation h) (j : ℕ) (i : I) :
    c.column (moveTable (Motion.spin t g * R.perm k) f) (k * p) j i =
      c.column f p j i + reduce (h i) m (pull (R.perm (k * p)) g i) := by
  unfold column
  rw [map_mul, pull_shift]
  unfold shift
  rw [map_add]
  exact congrArg (_ + ·) (reduce_change (a := h i) (b := h i) rfl (c.height j) _).symm

/-- If the placed diagrams agree, the relative motion fixes all their
labels and has no rotational component. -/
theorem agreement {p k : G} {j : ℕ}
    (eq : R.act p (c.chain.seq j) = R.act k (c.chain.seq j)) :
    R.perm p * (R.perm k)⁻¹ ∈ Fix h t (R.labels (R.act k (c.chain.seq j))) := by
  refine mem_Fix.mpr ⟨?_, ?_⟩
  · rw [R.image]
    rintro _ ⟨l, hl, rfl⟩
    rw [Motion.mul_labels, Motion.inv_labels, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, (R.agree p k _).mp eq _ hl]
  · intro i _
    rw [Motion.mul_rot, Motion.inv_rot, R.pure p, R.pure k, Motion.reindex_zero,
      neg_zero, Motion.reindex_zero, add_zero]
    rfl

theorem same_rep (V : LocalFacts R r m A) {p k : G} {j : ℕ}
    (eq : R.act p (c.chain.seq j) = R.act k (c.chain.seq j))
    (a : (system r).Name) (x : A.system.CanonicalFibre B) :
    A.Represents (R.act p (c.chain.seq j)) (R.perm p • a) x ↔
      A.Represents (R.act k (c.chain.seq j)) (R.perm k • a) x := by
  rw [eq]
  exact V.same_motion (c.agreement eq)

theorem spin_mem (p : G) (j : ℕ) (g : Rotation h) (hg : On (c.W j) g) :
    Motion.reindex (R.perm p).permI (R.perm p).levelI ((2 ^ m : ℕ) • g) ∈
      rotationGroup h Lᶜ m := by
  have unpinned (i : I) : (R.perm p).permI i ∈ Lᶜ ↔ i ∈ Lᶜ := by
    apply not_congr
    constructor
    · intro hi
      exact ((R.perm p).permI.injective (R.pin p _ hi)) ▸ hi
    · intro hi
      rwa [R.pin p _ hi]
  exact reindex_mem_rotationGroup _ _ unpinned
    ⟨g, hg.mono (fun _ hi => hi.2), rfl⟩

/-- A concrete presentation using all placements and actual representatives.
The anchor placement is only used in the proof of countability and
to witness the existence of a low position in the target ideal. -/
def presentation (V : LocalFacts R r m A) (p : R.Place c.ideal B)
    (a : I ⊕ S → Cut → Bool) (ha : Function.Injective a) (f : Table h t) :
    letI := V.action (c.base p)
    Presentation h m (system r).Name c.W (R.Place c.ideal B) D
      (rotationGroup h (R.core B) m) (A.system.CanonicalFibre B) := by
  letI := V.action (c.base p)
  exact {
    chains :=   R.rename.allChains c.chain p (R.rootBits a) (R.rootBits_inj ha)
    inhabited := ⟨p⟩
    marker k := c.column f k.val
    rep k j b x := A.Represents (R.act k.val (c.chain.seq j)) (R.perm k.val • b) x
    covers k j x := by
      obtain ⟨b, hb⟩ := LocalNames.exists_rep ((k.property _).mpr (c.chain.seq_mem j)) x
      exact ⟨(R.perm k.val)⁻¹ • b, by rw [smul_inv_smul]; exact hb⟩
    unique hx hy := hx.unique hy
    small _ := name_exceptional_countable r _ _
    same_rep eq := c.same_rep V eq
    same_marker eq := c.same_column f eq
    descend k j g hg := by
      have mem := c.spin_mem k.val j g hg
      refine ⟨⟨_, restrict_mem_rotationGroup mem⟩, ?_⟩
      intro b x hx
      rw [push_name]
      exact V.descend (c.base p) mem (c.low_placed k.val j) hx
  }

end Reference
end
end Halving.Codes
