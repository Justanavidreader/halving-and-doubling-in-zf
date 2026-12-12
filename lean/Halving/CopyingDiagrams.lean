/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
A loop fixing the marked position yields a relabelling into its cone. -/

import Halving.Copying
import Halving.DiagramsAction
import Halving.SupportPlacement

/-!
# Copy placements on the labelled diagrams

A loop fixing b gives a relabelling down to its own cone. The construction
extends the prescribed map of labels separately at each level. In the
product the motion fixes the entire other side and has zero rotation.
-/

namespace Halving.Copying

open Halving.Diagrams Halving.Diagrams.Levels Halving.Support
open scoped Cardinal

universe u w z

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ} {C : Levels.{u}}

/-- A small, level-preserving partial prescription extends to a full
permutation at each level, even when the prescribed image is not the domain. -/
theorem extend_by_level (large : LargeLevels h) {R : Set I} (small : #R ≤ ℵ₁)
    (f : I → I) (inj : Set.InjOn f R) (grade : ∀ i, h (f i) = h i) :
    ∃ π : Equiv.Perm I, (∀ i, h (π i) = h i) ∧ ∀ i ∈ R, π i = f i := by
  let B (n : ℕ) := {i : I // h i = n}
  let incl (n : ℕ) : B n → I := Subtype.val
  let fn (n : ℕ) : B n → B n := fun i ↦ ⟨f i.val, (grade i.val).trans i.property⟩
  have on_level (n : ℕ) :
      ∃ π : Equiv.Perm (B n), ∀ i : B n, i.val ∈ R → π i = fn n i := by
    cases isEmpty_or_nonempty (B n) with
    | inl _ => exact ⟨1, fun i ↦ isEmptyElim i⟩
    | inr nonempty =>
      have hB : ℵ₁ < #(B n) := by
        obtain ⟨⟨i,rfl⟩⟩ := nonempty
        exact large i
      have size : #(incl n ⁻¹' R) ≤ ℵ₁ :=
        (Cardinal.mk_preimage_of_injective (incl n) R (show Function.Injective (incl n) from
          Subtype.val_injective)).trans small
      exact extend_injOn (f := fn n)
        (fun _ hi _ hj e ↦ Subtype.ext (inj hi hj (congrArg Subtype.val e))) size hB
  choose π hπ using on_level
  let P : Equiv.Perm I := (Equiv.sigmaFiberEquiv h).symm.trans
    ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv h))
  let lift (i : I) : B (h i) := ⟨i,rfl⟩
  exact ⟨P, fun i ↦ (π _ (lift i)).property,
    fun i hi ↦ congrArg Subtype.val (hπ _ (lift i) hi)⟩

/-- One loop in the arrow category gives a permutation of the labelling
pool. Every continuation of b is fixed pointwise. -/
theorem place_loop (small : C.SmallArrows) (large : LargeLevels h)
    (r : C.Diagram h) (b : C.Arrow r.level) (m : C.Hom r.level r.level)
    (fix : C.mul m b.val = b.val) :
    ∃ π : Equiv.Perm I, ∃ hp : ∀ i, h (π i) = h i,
      r.rename π hp = r.sub ⟨_, m⟩ ∧ ∀ i ∈ (r.sub b).labels, π i = i := by
  classical
  let f : I → I := fun i ↦ if hi : i ∈ r.labels
    then r.lab (C.front m (Classical.choose hi)) else i
  have eq (a : C.Arrow r.level) : f (r.lab a) = r.lab (C.front m a) := by
    have hi : r.lab a ∈ r.labels := ⟨a,rfl⟩
    simp only [f, hi, ↓reduceDIte, r.inj (Classical.choose_spec hi)]
  have inj : Set.InjOn f r.labels := by
    rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩ e
    rw [eq,eq] at e
    have em := r.inj e
    exact congrArg r.lab (le_antisymm ((C.front_le_iff m).mp em.le)
      ((C.front_le_iff m).mp em.ge))
  have grade (i : I) : h (f i) = h i := by
    by_cases hi : i ∈ r.labels
    · obtain ⟨a,rfl⟩ := hi
      rw [eq, r.grade, r.grade]
      rfl
    · simp [f,hi]
  obtain ⟨π,hπ,go⟩ := extend_by_level large (Cardinal.mk_range_le.trans (small r.level))
    f inj grade
  have place (a : C.Arrow r.level) : π (r.lab a) = r.lab (C.front m a) :=
    (go _ ⟨a,rfl⟩).trans (eq a)
  refine ⟨π,hπ,?_,?_⟩
  · unfold Diagram.rename Diagram.sub
    congr 1
    exact funext place
  · rintro _ ⟨a,rfl⟩
    change C.Arrow b.dst at a
    change π (r.lab (C.front b.val a)) = _
    rw [place]
    exact congrArg r.lab (congrArg (Arrow.mk a.dst) (by
      change C.mul m (C.mul b.val a.val) = C.mul b.val a.val
      rw [← C.assoc,fix]))

/-- A family of inserted loops and the prefix information at its two
distinguished subdiagrams. -/
structure Probes (r : C.Diagram h) (A : Type w) where
  a : C.Arrow r.level
  b : C.Arrow r.level
  ab : a ≤ b
  U : Set (C.Arrow r.level)
  loop : A → C.Hom r.level r.level
  fix : ∀ i, C.mul (loop i) b.val = b.val
  profile : ∀ i, {x | x ≤ (⟨_, loop i⟩ : C.Arrow r.level)} ∩ {x | x ≤ a} = U
  outside : ∀ i x, x ≤ a → x ∉ U → Joins x ⟨_,loop i⟩ b
  pairs : ∀ i j, i ≠ j → Joins ⟨_,loop i⟩ ⟨_,loop j⟩ b

namespace Probes

variable {r : C.Diagram h} {A : Type w} (P : Probes r A)

abbrev copy (i : A) : C.Diagram h := r.sub ⟨_, P.loop i⟩

theorem common (i : A) : P.copy i ≤ r.sub P.b :=
  (r.sub_le_iff _ _).mpr ⟨P.b.val,P.fix i⟩

theorem overlap {i j : A} (hne : i ≠ j) :
    (P.copy i).labels ∩ (P.copy j).labels = (r.sub P.b).labels :=
  r.sub_inter (P.pairs i j hne)

private theorem cond_join {x y z : C.Diagram h} (j : Joins x y z) :
    Joins (x : C.Condition h) y z := by
  refine ⟨WithTop.coe_le_coe.mpr j.left, WithTop.coe_le_coe.mpr j.right, ?_⟩
  intro d hx hy
  induction d using WithTop.recTopCoe with
  | top => exact le_top
  | coe w => exact WithTop.coe_le_coe.mpr (j.least
      (WithTop.coe_le_coe.mp hx) (WithTop.coe_le_coe.mp hy))

/-- From the prefix profile to the actual forcing order. -/
theorem layout :
    Layout (r : C.Condition h) (r.sub P.a) (r.sub P.b)
      ((fun a ↦ (r.sub a : C.Condition h)) '' P.U)
      (fun i ↦ (P.copy i : C.Condition h)) := by
  refine ⟨WithTop.coe_le_coe.mpr (r.le_sub _),
    WithTop.coe_le_coe.mpr ((r.sub_le_iff _ _).mpr P.ab),
    fun i ↦ WithTop.coe_le_coe.mpr (r.le_sub _),
    fun i ↦ WithTop.coe_le_coe.mpr (P.common i), ?_, ?_,
    fun i j hne ↦ cond_join (r.sub_joins (P.pairs i j hne))⟩
  · rintro i _ ⟨x,hx,rfl⟩
    rw [← P.profile i] at hx
    exact WithTop.coe_le_coe.mpr ((r.sub_le_iff _ _).mpr hx.1)
  · intro i d rd da hn
    obtain ⟨d,rfl,hd⟩ := WithTop.le_coe_iff.mp da
    obtain ⟨x,rfl⟩ := r.le_iff.mp (WithTop.coe_le_coe.mp rd)
    have hu : x ∉ P.U := fun hx ↦ hn ⟨x,hx,rfl⟩
    exact cond_join (r.sub_joins (P.outside i x ((r.sub_le_iff _ _).mp hd) hu))

end Probes
end Halving.Copying
