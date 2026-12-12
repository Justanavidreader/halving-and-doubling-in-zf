/- Paper reference: Halving-and-doubling.latex, §7, Lemma 7.
Motions relabel the live representatives and preserve their condition codes. -/

import Halving.RowLink
import Halving.CodesRawMove

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.Cycles

namespace Halving.Codes.Row

noncomputable section

universe u v

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}


variable (a a' : Row F R m) (k : R.Place a.J a'.J)

def rotationEquiv : a.K ≃+ a'.K :=
  reindexRotationGroup (R.perm k.val).permI (R.perm k.val).levelI (R.core_move k) m

variable (g : Rotation h)

local notation "Nm" => SymmetricSystem.Name (system (Motion.sumProductAction B d))
local notation "μ" => Motion.spin t g * R.perm k.val
local notation "E" => Motion.sumAction h t B (Motion.spin t g * R.perm k.val)

theorem move_vadd (l : a.K) (x : Nm) :
    μ • (l +ᵥ x) = a.rotationEquiv a' k l +ᵥ (μ • x) := by
  change μ • (l.val +ᵥ x) = _
  rw [push_name]
  rfl

variable
  (T : ∀ p, (a.names p).Transport (a'.names ((Motion.sumAction h t B (Motion.spin t g * R.perm k.val)) p)))
  (diag : ∀ p v, (T p).diag v = R.act k.val v)
  (name : ∀ p (x : (system (Motion.sumProductAction B d)).Name), (T p).name x = (Motion.spin t g * R.perm k.val) • x)
  (scope : R.act k.val a.scope = a'.scope)

include diag name scope in
theorem equal_move_iff (p : SumData h t B) (x y : Nm) :
    a.Equal p x y ↔ a'.Equal (E p) (μ • x) (μ • y) := by
  have test (l : a.K) :
      (a.names p).eq a.scope (l +ᵥ x) (l +ᵥ y) ↔
        (a'.names (E p)).eq a'.scope (a.rotationEquiv a' k l +ᵥ (μ • x))
          (a.rotationEquiv a' k l +ᵥ (μ • y)) := by
    simpa only [diag, scope, name, a.move_vadd a' k g] using
      (T p).eq_iff a.scope (l +ᵥ x) (l +ᵥ y)
  constructor
  · intro eq l
    obtain ⟨l, rfl⟩ := (a.rotationEquiv a' k).surjective l
    exact (test l).mp (eq l)
  · exact fun eq l => (test l).mpr (eq _)

include diag name scope in
private theorem represents_move_iff (p : SumData h t B) (x : Nm) :
    (∃ X : (a.names p).system.CanonicalFibre a.J, (a.names p).Represents a.scope x X) ↔
      ∃ X' : (a'.names (E p)).system.CanonicalFibre a'.J,
        (a'.names (E p)).Represents a'.scope (μ • x) X' := by
  have image : (T p).diag '' a.J = a'.J := by
    ext v
    obtain ⟨s, rfl⟩ := (T p).diag.surjective v
    have him : (T p).diag s ∈ (T p).diag '' a.J ↔ s ∈ a.J :=
      ⟨fun ⟨_, hx, he⟩ => (T p).diag.injective he ▸ hx, Set.mem_image_of_mem _⟩
    rw [him, diag]
    exact (k.property s).symm
  let target (J : Set (Set.Iic base)) (s : Set.Iic base)
      (y : Nm) :=
    ∃ Y : (a'.names (Motion.sumAction h t B μ p)).system.CanonicalFibre J,
      (a'.names (Motion.sumAction h t B μ p)).Represents s y Y
  suffices (∃ X : (a.names p).system.CanonicalFibre a.J, (a.names p).Represents a.scope x X) ↔
      target ((T p).diag '' a.J) ((T p).diag a.scope) ((T p).name x) by
    have hs := congrArg₂ (fun J s => target J s ((T p).name x)) image ((diag p a.scope).trans scope)
    exact this.trans (iff_of_eq (hs.trans (congrArg (target a'.J a'.scope) (name p x))))
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨_, (LocalNames.Represents.move_iff (T p)).mpr hX⟩
  · rintro ⟨X, hX⟩
    obtain ⟨Y, rfl⟩ := ((T p).canonical a.J).surjective X
    exact ⟨Y, (LocalNames.Represents.move_iff (T p)).mp hX⟩

include diag name scope in
theorem live_move_iff (H : Set a.K) (p : SumData h t B) (x : Nm) :
    a.Live H p x ↔ a'.Live (a.rotationEquiv a' k '' H) (E p) (μ • x) := by
  have fix (q : SumData h t B) (l : a.K) :
      a.Equal q (l +ᵥ x) x ↔ a'.Equal (E q) (a.rotationEquiv a' k l +ᵥ (μ • x)) (μ • x) := by
    rw [← a.move_vadd a' k g]
    exact a.equal_move_iff a' k g T diag name scope q _ _
  have mem (l : a.K) : a.rotationEquiv a' k l ∈ a.rotationEquiv a' k '' H ↔ l ∈ H :=
    ⟨fun ⟨_, hl, he⟩ => (a.rotationEquiv a' k).injective he ▸ hl, Set.mem_image_of_mem _⟩
  constructor
  · intro live v hv
    obtain ⟨q, rfl⟩ := (E).surjective v
    obtain ⟨hrep, hf⟩ := live q ((E).le_iff_le.mp hv)
    refine ⟨(a.represents_move_iff a' k g T diag name scope q x).mp hrep, ?_⟩
    intro l
    obtain ⟨l, rfl⟩ := (a.rotationEquiv a' k).surjective l
    exact (fix q l).symm.trans ((hf l).trans (mem l).symm)
  · intro live q hq
    obtain ⟨hrep, hf⟩ := live (E q) ((E).monotone hq)
    exact ⟨(a.represents_move_iff a' k g T diag name scope q x).mpr hrep,
      fun l => (fix q l).trans ((hf _).trans (mem l))⟩

private def inversePlace : R.Place a'.J a.J := ⟨k.val⁻¹, fun v => by
  have H := k.property (R.act k.val⁻¹ v)
  have e : R.act k.val (R.act k.val⁻¹ v) = v := by rw [map_inv]; exact (R.act k.val).apply_symm_apply v
  exact (e ▸ H).symm⟩

private theorem motion_inv :
    Motion.spin t (pull (R.perm k.val) (-g)) * R.perm (a.inversePlace a' k).val = (μ)⁻¹ := by
  change Motion.spin t (pull (R.perm k.val) (-g)) * R.perm k.val⁻¹ = _
  have spin_neg : (Motion.spin t g)⁻¹ = Motion.spin t (-g) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← Motion.spin_add, add_neg_cancel, Motion.spin_zero]
  rw [map_inv, mul_inv_rev, spin_neg]
  calc
    _ = (R.perm k.val)⁻¹ * (R.perm k.val * Motion.spin t (pull (R.perm k.val) (-g))) *
        (R.perm k.val)⁻¹ := by rw [inv_mul_cancel_left]
    _ = _ := by rw [← pull_spin, mul_assoc ((R.perm k.val)⁻¹), mul_assoc,
      mul_inv_cancel, mul_one]

/-- A transport read backwards with an identified endpoint. -/
private def reverseTransport {Z : Type u} {N : Type v} [PartialOrder Z]
    {A A' A'' : LocalNames Z N} (T : A.Transport A') (he : A' = A'') :
    A''.Transport A where
  diag := T.diag.symm
  name := T.name.symm
  adm_iff v x := by
    subst A''
    simpa only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply] using
      (T.adm_iff (T.diag.symm v) (T.name.symm x)).symm
  eq_iff v x y := by
    subst A''
    simpa only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply] using
      (T.eq_iff (T.diag.symm v) (T.name.symm x) (T.name.symm y)).symm

include diag name scope in
theorem raw_move_iff (b : Cut ↪ B) (href : a.ref = a'.ref) (hg : On Lᶜ g)
    (p : SumData h t B) (x y : Nm) (z : Code h m Nm) :
    a.ref.raw b a.names a.J a.scope p x y z ↔
      a'.ref.raw b a'.names a'.J a'.scope (E p) (μ • x) (μ • y) z := by
  constructor
  · intro hraw
    rw [← href, ← scope]
    exact hraw.move a'.facts k g hg T diag name
  · intro hraw
    let k' := a.inversePlace a' k
    let g' := pull (R.perm k.val) (-g)
    let E' := Motion.sumAction h t B (Motion.spin t g' * R.perm k'.val)
    have e' : E' = (E).symm := by
      change Motion.sumAction h t B (Motion.spin t g' * R.perm k'.val) = _
      rw [a.motion_inv a' k g, map_inv]
      rfl
    have back (w : SumData h t B) : E (E' w) = w := by
      rw [e']
      exact (E).apply_symm_apply w
    let T' (w : SumData h t B) : (a'.names w).Transport (a.names (E' w)) :=
      reverseTransport (T (E' w)) (congrArg a'.names (back w))
    have dg (w : SumData h t B) (v : Set.Iic base) : (T' w).diag v = R.act k'.val v := by
      change (T (E' w)).diag.symm v = (R.act k.val⁻¹) v
      rw [map_inv]
      apply (T (E' w)).diag.injective
      rw [OrderIso.apply_symm_apply, diag]
      exact (R.act k.val).apply_symm_apply v |>.symm
    have nm (w : SumData h t B) (x : Nm) : (T' w).name x = (Motion.spin t g' * R.perm k'.val) • x := by
      change (T (E' w)).name.symm x = (Motion.spin t g' * R.perm k'.val) • x
      rw [a.motion_inv a' k g]
      apply (T (E' w)).name.injective
      rw [Equiv.apply_symm_apply, name, smul_inv_smul]
    have hg' : On Lᶜ g' :=
      fun i hi => pull_pin (R.pin _ i (not_not.mp hi)) (by simp [hg i hi])
    have hscope : R.act k'.val a'.scope = a.scope := by
      change R.act k.val⁻¹ a'.scope = a.scope
      rw [map_inv, ← scope]
      exact (R.act k.val).symm_apply_apply a.scope
    have hraw' := hraw.move a.facts k' g' hg' T' dg nm
    change a'.ref.raw b a.names a.J (R.act k'.val a'.scope) (E' (E p))
      ((Motion.spin t g' * R.perm k'.val) • (μ • x))
      ((Motion.spin t g' * R.perm k'.val) • (μ • y)) z at hraw'
    rw [← href, hscope, e', OrderIso.symm_apply_apply, a.motion_inv a' k g,
      inv_smul_smul, inv_smul_smul] at hraw'
    exact hraw'

/-- Motion of the first condition, the ideal and the representatives preserves
the code as read in the common reference presentation. -/
def linkMotion (b : Cut ↪ B) (H : Set a.K) (href : a.ref = a'.ref) (hg : On Lᶜ g) :
    ConditionCodes.Link (a.codes b H) (a'.codes b (a.rotationEquiv a' k '' H)) E where
  rotation := a.rotationEquiv a' k
  rel p x x' := a.Live H p x ∧ x' = μ • x
  mono := fun hq ⟨hx, he⟩ => ⟨fun q h => hx q (h.trans hq), he⟩
  lives := fun {p x x'} ⟨hx, he⟩ =>
    ⟨hx, he ▸ (a.live_move_iff a' k g T diag name scope H p x).mp hx⟩
  forth := fun hx => ⟨_, hx, rfl⟩
  back := by
    intro p x' hx'
    obtain ⟨x, rfl⟩ := (MulAction.toPerm (μ) : Nm ≃ Nm).surjective x'
    exact ⟨x, (a.live_move_iff a' k g T diag name scope H p x).mpr hx', rfl⟩
  shift_iff := by
    rintro p x y x' y' ⟨_, rfl⟩ ⟨_, rfl⟩ l
    change a.Equal p (l +ᵥ x) y ↔ a'.Equal (E p) (a.rotationEquiv a' k l +ᵥ (μ • x)) (μ • y)
    rw [← a.move_vadd a' k g]
    exact a.equal_move_iff a' k g T diag name scope p _ _
  describes_iff := by
    rintro p x y x' y' z ⟨_, rfl⟩ ⟨_, rfl⟩
    have eq (l : a.K) (x u : Nm) :
        a.Equal p (l +ᵥ x) u ↔ a'.Equal (E p) (a.rotationEquiv a' k l +ᵥ (μ • x)) (μ • u) := by
      rw [← a.move_vadd a' k g]
      exact a.equal_move_iff a' k g T diag name scope p _ _
    constructor
    · rintro ⟨u, v, hraw, l, hx, hy⟩
      exact ⟨μ • u, μ • v, (a.raw_move_iff a' k g T diag name scope b href hg p u v z).mp hraw,
        a.rotationEquiv a' k l, (eq l x u).mp hx, (eq l y v).mp hy⟩
    · rintro ⟨u', v', hraw, l', hx, hy⟩
      obtain ⟨u, rfl⟩ := (MulAction.toPerm (μ) : Nm ≃ Nm).surjective u'
      obtain ⟨v, rfl⟩ := (MulAction.toPerm (μ) : Nm ≃ Nm).surjective v'
      obtain ⟨l, rfl⟩ := (a.rotationEquiv a' k).surjective l'
      exact ⟨u, v, (a.raw_move_iff a' k g T diag name scope b href hg p u v z).mpr hraw,
        l, (eq l x u).mpr hx, (eq l y v).mpr hy⟩

end
end Halving.Codes.Row
