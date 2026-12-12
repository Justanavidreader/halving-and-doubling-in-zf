/- Paper reference: Halving-and-doubling.latex, §3.
The semidirect action applies the rotation after the level-preserving permutation. -/

import Halving.CyclesBasic
import Mathlib

/-!
# The group of symmetries of the two forcing factors

The group in Section 3 of *Halving and doubling* is the semidirect product of the
direct sum of cyclic groups with all permutations within levels on each side.
We use explicit coordinates to keep the transport of dependent types visible.
The rotation is applied **after** the permutation.
-/

namespace Halving.Support

open Halving.Cycles
noncomputable section
universe u v

/-- Identify cycle coordinates at equal levels. -/
def change {a b : ℕ} (e : a = b) : C a ≃+ C b := e ▸ AddEquiv.refl (C a)

@[simp] theorem change_refl {a : ℕ} (x : C a) : change rfl x = x := rfl

@[simp] theorem change_trans {a b c : ℕ} (e : a = b) (f : b = c) (x : C a) :
    change f (change e x) = change (e.trans f) x := by subst b; subst c; rfl

theorem reduce_change {a b c d : ℕ} (e : a = b) (f : c = d) (x : C a) :
    reduce b d (change e x) = change (congrArg₂ min e f) (reduce a c x) := by
  subst b; subst d; rfl

/-- Reindexing a dependent coordinate along an equality of its index. -/
theorem change_index {I : Type*} {h : I → ℕ} {i j : I}
    (x : ∀ k, C (h k)) (e : h i = h j) (p : i = j) :
    change e (x i) = x j := by subst j; rfl

variable {I : Type u} {S : Type v}

/-- Finite rotations, including the trivial factor at any height zero. -/
abbrev Rotation (h : I → ℕ) := Π₀ i, C (h i)

/-- A pair of level-preserving permutations and a finitely supported rotation. -/
@[ext] structure Motion (h : I → ℕ) (t : S → ℕ) where
  rot : Rotation h
  permI : Equiv.Perm I
  permS : Equiv.Perm S
  levelI : ∀ i, h (permI i) = h i
  levelS : ∀ s, t (permS s) = t s

variable {h : I → ℕ} {t : S → ℕ}

namespace Motion

theorem inv_level {J : Type*} {b : J → ℕ} {π : Equiv.Perm J}
    (hb : ∀ j, b (π j) = b j) (j : J) : b (π.symm j) = b j := by
  simpa using (hb (π.symm j)).symm

theorem levelI_symm (g : Motion h t) (i : I) : h (g.permI.symm i) = h i :=
  inv_level g.levelI i

theorem levelS_symm (g : Motion h t) (s : S) : t (g.permS.symm s) = t s :=
  inv_level g.levelS s

/-- The permutation action on the direct sum. -/
def reindex (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) (a : Rotation h) : Rotation h :=
  DFinsupp.mapRange (fun i => change (inv_level hp i)) (fun _ => map_zero _)
    (DFinsupp.equivCongrLeft π a)

theorem reindex_apply (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i)
    (a : Rotation h) (i : I) :
    reindex π hp a i = change (inv_level hp i) (a (π.symm i)) := rfl

@[simp] theorem reindex_one (hp : ∀ i, h ((1 : Equiv.Perm I) i) = h i)
    (a : Rotation h) : reindex 1 hp a = a := by
  apply DFinsupp.ext; intro i; rfl

@[simp] theorem reindex_zero (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i) :
    reindex π hp 0 = 0 := by
  apply DFinsupp.ext; intro i; simp [reindex_apply]

@[simp] theorem reindex_add (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i)
    (a b : Rotation h) : reindex π hp (a + b) = reindex π hp a + reindex π hp b := by
  apply DFinsupp.ext; intro i; simp [reindex_apply]

theorem reindex_mul (π τ : Equiv.Perm I) (hp : ∀ i, h (π i) = h i)
    (hq : ∀ i, h (τ i) = h i) (hr : ∀ i, h ((π * τ) i) = h i)
    (a : Rotation h) : reindex (π * τ) hr a = reindex π hp (reindex τ hq a) := by
  apply DFinsupp.ext; intro i
  simp only [reindex_apply, change_trans]
  rfl

theorem reindex_fixed (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i)
    (a : Rotation h) {i : I} (hi : π i = i) : reindex π hp a i = a i :=
  change_index (h := h) (fun j => a j) _ (π.symm_apply_eq.mpr hi.symm)

instance : One (Motion h t) := ⟨⟨0, 1, 1, fun _ => rfl, fun _ => rfl⟩⟩

instance : Mul (Motion h t) where
  mul g k := ⟨g.rot + reindex g.permI g.levelI k.rot, g.permI * k.permI,
    g.permS * k.permS, fun i => (g.levelI _).trans (k.levelI i),
    fun s => (g.levelS _).trans (k.levelS s)⟩

instance : Inv (Motion h t) where
  inv g := ⟨-reindex g.permI⁻¹ g.levelI_symm g.rot, g.permI⁻¹, g.permS⁻¹,
    g.levelI_symm, g.levelS_symm⟩

@[simp] theorem one_rot : (1 : Motion h t).rot = 0 := rfl
@[simp] theorem one_permI : (1 : Motion h t).permI = 1 := rfl
@[simp] theorem one_permS : (1 : Motion h t).permS = 1 := rfl
theorem mul_rot (g k : Motion h t) :
    (g * k).rot = g.rot + reindex g.permI g.levelI k.rot := rfl
@[simp] theorem mul_permI (g k : Motion h t) :
    (g * k).permI = g.permI * k.permI := rfl
@[simp] theorem mul_permS (g k : Motion h t) :
    (g * k).permS = g.permS * k.permS := rfl
theorem inv_rot (g : Motion h t) : g⁻¹.rot = -reindex g.permI⁻¹ g.levelI_symm g.rot := rfl
@[simp] theorem inv_permI (g : Motion h t) : g⁻¹.permI = g.permI⁻¹ := rfl
@[simp] theorem inv_permS (g : Motion h t) : g⁻¹.permS = g.permS⁻¹ := rfl

instance : Group (Motion h t) where
  one_mul g := by apply Motion.ext <;> simp [mul_rot]
  mul_one g := by apply Motion.ext <;> simp [mul_rot]
  mul_assoc g k l := by
    apply Motion.ext
    · rw [mul_rot, mul_rot, mul_rot, mul_rot, reindex_add, add_assoc]
      exact congrArg (fun a => g.rot + (reindex g.permI g.levelI k.rot + a))
        (reindex_mul g.permI k.permI g.levelI k.levelI (g * k).levelI l.rot)
    · simp [mul_assoc]
    · simp [mul_assoc]
  inv_mul_cancel g := by
    apply Motion.ext
    · rw [mul_rot, inv_rot]; exact neg_add_cancel _
    · simp
    · simp

/-- The permutation action on a specified coordinate followed by translation. -/
theorem mul_rot_at (g k : Motion h t) (i : I) :
    (g * k).rot (g.permI i) =
      g.rot (g.permI i) + change (g.levelI i).symm (k.rot i) := by
  rw [mul_rot, DFinsupp.add_apply, reindex_apply]
  congr 1
  have htransport : ∀ j : I, ∀ e : h j = h (g.permI i), j = i →
      change e (k.rot j) = change (g.levelI i).symm (k.rot i) := by
    rintro j e rfl; rfl
  exact htransport _ _ (g.permI.symm_apply_apply i)

theorem mul_rot_fixed (g k : Motion h t) {i : I} (hi : g.permI i = i) :
    (g * k).rot i = g.rot i + k.rot i := by
  rw [mul_rot, DFinsupp.add_apply, reindex_fixed _ _ _ hi]

/-- Pure rotations and pure permutations give the two factors. -/
def spin (t : S → ℕ) (a : Rotation h) : Motion h t :=
  ⟨a, 1, 1, fun _ => rfl, fun _ => rfl⟩

def relabel (π : Equiv.Perm I) (σ : Equiv.Perm S) (hp : ∀ i, h (π i) = h i)
    (hs : ∀ s, t (σ s) = t s) : Motion h t := ⟨0, π, σ, hp, hs⟩

@[simp] theorem spin_rot (t : S → ℕ) (a : Rotation h) : (spin t a).rot = a := rfl
@[simp] theorem spin_permI (t : S → ℕ) (a : Rotation h) : (spin t a).permI = 1 := rfl
@[simp] theorem spin_permS (t : S → ℕ) (a : Rotation h) : (spin t a).permS = 1 := rfl
@[simp] theorem spin_zero (h : I → ℕ) (t : S → ℕ) : spin t (0 : Rotation h) = 1 := rfl
theorem spin_add (t : S → ℕ) (a b : Rotation h) :
    spin t (a + b) = spin t a * spin t b := by apply Motion.ext <;> simp [mul_rot]

theorem factor (g : Motion h t) :
    spin t g.rot * relabel g.permI g.permS g.levelI g.levelS = g := by
  apply Motion.ext <;> simp [mul_rot, relabel]

theorem mul_spin (g : Motion h t) (a : Rotation h) :
    g * spin t a = spin t (reindex g.permI g.levelI a) * g := by
  apply Motion.ext <;> simp [mul_rot, add_comm]

theorem spin_comm (t : S → ℕ) (a b : Rotation h) :
    spin t a * spin t b = spin t b * spin t a := by rw [← spin_add, ← spin_add, add_comm]


instance : MulAction (Motion h t) (Point h) where
  smul g x := ⟨g.permI x.1, change (g.levelI x.1).symm x.2 + g.rot (g.permI x.1)⟩
  one_smul := by
    rintro ⟨i, x⟩
    change Sigma.mk (β := fun i => C (h i)) i (x + 0) = _
    rw [add_zero]
  mul_smul := by
    rintro g k ⟨i, x⟩
    change Sigma.mk (β := fun i => C (h i)) (g.permI (k.permI i))
        (change ((k.levelI i).symm.trans (g.levelI (k.permI i)).symm) x + (g * k).rot (g.permI (k.permI i))) =
      Sigma.mk (β := fun i => C (h i)) (g.permI (k.permI i))
        (change (g.levelI _).symm (change (k.levelI i).symm x + k.rot (k.permI i)) +
          g.rot (g.permI (k.permI i)))
    rw [mul_rot_at, map_add, change_trans, add_assoc, add_comm (g.rot _)]

@[simp] theorem smul_mk (g : Motion h t) (i : I) (x : C (h i)) :
    g • (⟨i, x⟩ : Point h) =
      ⟨g.permI i, change (g.levelI i).symm x + g.rot (g.permI i)⟩ := rfl

@[simp] theorem spin_smul (t : S → ℕ) (a : Rotation h) (x : Point h) :
    spin t a • x = rotate (h := h) a x := rfl

/-- The point action detects exactly the vanishing and fixed-site conditions. -/
theorem smul_mk_fixed (g : Motion h t) (i : I) (x : C (h i)) :
    g • (⟨i, x⟩ : Point h) = ⟨i, x⟩ ↔ g.permI i = i ∧ g.rot i = 0 := by
  have haux : ∀ j : I, ∀ e : h i = h j,
      (⟨j, change e x + g.rot j⟩ : Point h) = ⟨i, x⟩ ↔ j = i ∧ g.rot i = 0 := by
    intro j e
    by_cases hj : j = i
    · subst j
      simp
    · exact iff_of_false (fun he => hj (congrArg Sigma.fst he)) (fun he => hj he.1)
  exact haux _ _

/-- The move by 2^n at one index, recorded in the direct sum. -/
def high (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) : Motion h t := by
  classical
  exact spin t (DFinsupp.single i (↑(2 ^ n : ℕ) : C (h i)) : Rotation h)

@[simp] theorem high_permI (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) :
    (high h t i n).permI = 1 := rfl
@[simp] theorem high_permS (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) :
    (high h t i n).permS = 1 := rfl

theorem high_rot (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) :
    (fun j => (high h t i n).rot j) = step h i n := by
  classical
  funext j
  by_cases hji : j = i
  · subst j; simp [high]
  · simp [high, DFinsupp.single_eq_of_ne hji, step_other hji]

@[simp] theorem high_rot_apply (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) (j : I) :
    (high h t i n).rot j = step h i n j := congrFun (high_rot h t i n) j

@[simp] theorem high_smul (t : S → ℕ) (i : I) (n : ℕ) (x : Point h) :
    high h t i n • x = rotate (step h i n) x := by
  rw [← high_rot h t]
  rfl

theorem high_moves (t : S → ℕ) {i : I} {n : ℕ} (hi : n < h i) (x : C (h i)) :
    high h t i n • (⟨i, x⟩ : Point h) ≠ ⟨i, x⟩ := by
  rw [high_smul]; exact rotate_step_ne hi x

theorem high_fixes (t : S → ℕ) {i : I} {x : Point h} (hx : x.1 ≠ i) (n : ℕ) :
    high h t i n • x = x := by rw [high_smul]; exact rotate_step_fixed hx n

/-- The permutation induced by a motion on the two disjoint pools. -/
def labels (g : Motion h t) : Equiv.Perm (I ⊕ S) := Equiv.sumCongr g.permI g.permS

@[simp] theorem labels_inl (g : Motion h t) (i : I) :
    g.labels (.inl i) = .inl (g.permI i) := rfl
@[simp] theorem labels_inr (g : Motion h t) (s : S) :
    g.labels (.inr s) = .inr (g.permS s) := rfl
@[simp] theorem one_labels : (1 : Motion h t).labels = 1 := by
  ext x; cases x <;> rfl
@[simp] theorem mul_labels (g k : Motion h t) :
    (g * k).labels = g.labels * k.labels := by ext x; cases x <;> rfl
@[simp] theorem inv_labels (g : Motion h t) :
    g⁻¹.labels = g.labels⁻¹ := rfl
@[simp] theorem spin_labels (t : S → ℕ) (a : Rotation h) :
    (spin t a).labels = 1 := one_labels (h := h) (t := t)
@[simp] theorem high_labels (h : I → ℕ) (t : S → ℕ) (i : I) (n : ℕ) :
    (high h t i n).labels = 1 := one_labels (h := h) (t := t)

end Motion
end
end Halving.Support
