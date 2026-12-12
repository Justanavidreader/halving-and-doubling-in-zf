/- Paper reference: Halving-and-doubling.latex, §§6.1 and 6.3, Lemma 5.
A finite packet of placed copies can be witnessed at one stronger data condition. -/

import Halving.CopyCertGeometry
import Halving.CopyCertTests
import Halving.CopyingLocality
import Halving.LocalityRotations

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes.Row

noncomputable section

universe u w

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  {a : Row F R m}


variable (a) in
/-- The replacement test evaluated at the original diagram. -/
abbrev ReplacementAt (root : D) (p : SumData h t B) (x : (system (Motion.sumProductAction B d)).Name) :=
  F.RepresentsAt (principal p) a.input a.rank a.scope.val root x

/-- A rotation preserves the locality of a name on any diagram. -/
theorem copy_spin_local (equivariant : F.Equivariant)
    (spin : ∀ g r, d (Motion.spin t g) r = r) {r : D} {x : (system (Motion.sumProductAction B d)).Name}
    (hx : F.Local r x) (g : Rotation h) : F.Local r (g +ᵥ x) := by
  have h := (F.local_iff equivariant (Motion.spin t g) r x).mp hx
  rwa [(F.sum_action _ ⊤ r).2, spin, ← name_vadd] at h

namespace CopySide

variable {A : Type w} {root : D} (C : CopySide a A root)
  {x : (system (Motion.sumProductAction B d)).Name} {p q e : SumData h t B}

abbrev placed (i : A) : D := F.onD (C.move i) a.scope.val

abbrev copyName (i : A) (x : (system (Motion.sumProductAction B d)).Name) : (system (Motion.sumProductAction B d)).Name := C.move i • x

abbrev packet (p : SumData h t B) (i : A) : SumData h t B :=
  F.onR (C.move i) (F.restrict p a.scope.val)

theorem fixed_input (i : A) : C.move i • a.input = a.input :=
  C.input_root _ (C.fixes i)

theorem transfer (i : A) (h : q ≤ C.packet p i) :
    ∃ e ≤ p, F.PreservesTrace (principal e) (principal q) a.scope.val (C.move i) :=
  F.transfer_principal _ _ _ _ h

theorem copy_adm (equivariant : F.Equivariant) (i : A)
    (tr : F.PreservesTrace (principal e) (principal q) a.scope.val (C.move i))
    (hx : F.AtData a.input a.rank e a.scope.val x) :
    F.Admissible (principal q) a.input a.rank (C.placed i) (C.copyName i x) := by
  have adm := (F.adm_iff_of_trace equivariant tr (F.local_mono a.scope.property a.local_input) x).mp
    (hx.adm (principal_self e))
  rwa [C.fixed_input] at adm

theorem copy_rep_iff (equivariant : F.Equivariant) (i : A)
    (tr : F.PreservesTrace (principal e) (principal q) a.scope.val (C.move i))
    (hx : F.Local a.scope.val x) {s : D} (hs : a.scope.val ≤ s) (hXs : F.Local s a.input) :
    a.ReplacementAt s e x ↔
      F.RepresentsAt (principal q) a.input a.rank (C.placed i) (F.onD (C.move i) s) (C.copyName i x) :=
  F.representsAt_iff equivariant tr (C.fixed_input i) hXs hs hx

theorem copy_misses (equivariant : F.Equivariant) (i : A)
    (tr : F.PreservesTrace (principal e) (principal q) a.scope.val (C.move i))
    (hx : F.Local a.scope.val x) (miss : ¬ a.ReplacementAt root e x) :
    ¬ F.RepresentsAt (principal q) a.input a.rank (C.placed i) root (C.copyName i x) := by
  have h := C.copy_rep_iff equivariant i tr hx C.source_root C.input_root
  rw [F.fixedD (C.fixes i)] at h
  exact fun r => miss (h.mpr r)

/-- Intersecting the unchanged axis with the placed copy reads that
axis on the copy. A forbidden position of the copied axis instead
intersects at the old root, where descent has been ruled out. -/
theorem copy_ideal (equivariant : F.Equivariant) (i : A)
    (tr : F.PreservesTrace (principal e) (principal q) a.scope.val (C.move i))
    (hx : F.AtData a.input a.rank e a.scope.val x)
    (hJ : F.idealAt a.input a.rank a.scope x e = a.J) (miss : ¬ a.ReplacementAt root e x)
    (adm : F.Admissible (principal q) a.input a.rank (C.placed i) (C.copyName i x)) :
    F.idealAt a.input a.rank a.scope (C.copyName i x) q = a.J := by
  let y := C.copyName i x
  have atCopy : a.ReplacementAt (C.placed i) q y :=
    ⟨y, adm, q, principal_self q, (system (Motion.sumProductAction B d)).atomic.eq_refl _ _⟩
  have missCopy := C.copy_misses equivariant i tr hx.1 miss
  have target_iff {u : D} (hu : C.placed i ≤ u) :
      a.ReplacementAt u q y ↔ F.RepresentsAt (principal q) a.input a.rank (C.placed i) u y :=
    F.representsAt_incl_iff (C.source_le i) hu adm.1
  have orig {s : Set.Iic base} (hs : a.scope ≤ s) :
      a.ReplacementAt s.val e x ↔ s ∈ a.J :=
    (F.representsAt_iff_idealAt hs).trans (hJ ▸ Iff.rfl)
  have copiedAxis (s : Set.Iic base) (hs : a.scope ≤ s) :
      a.ReplacementAt (C.copyAxis s).val q y ↔ C.copyAxis s ∈ a.J := by
    constructor
    · intro test
      by_contra absent
      have hm := C.forbidden i hs absent
      have bad := F.representsAt_meet hm (C.source_le i) (C.copy_le hs) C.input_root atCopy test
      exact missCopy ((target_iff hm.left).mp bad)
    · intro present
      exact F.representsAt_target_mono (C.allowed i hs present) atCopy
  have keptAxis (s : Set.Iic base) (hs : a.scope ≤ s) :
      a.ReplacementAt (C.keepAxis s).val q y ↔ C.keepAxis s ∈ a.J := by
    have hm := C.kept i hs
    have hks := C.keep_le hs
    have localInput := F.local_mono (C.keepAxis s).property a.local_input
    have transfer := C.copy_rep_iff equivariant i tr hx.1 hks localInput
    have localMoved := (F.local_iff equivariant (C.move i) (C.keepAxis s).val a.input).mp localInput
    rw [C.fixed_input] at localMoved
    rw [← orig hks, transfer, ← target_iff hm.left]
    exact ⟨fun has => F.representsAt_meet hm (C.source_le i) hks
        localMoved atCopy has,
      F.representsAt_target_mono hm.right⟩
  have split (v : SumData h t B) (z : (system (Motion.sumProductAction B d)).Name) (s : Set.Iic base) (hs : a.scope ≤ s) :
      a.ReplacementAt s.val v z ↔
        a.ReplacementAt (C.copyAxis s).val v z ∧ a.ReplacementAt (C.keepAxis s).val v z := by
    have hm := C.combine hs
    exact ⟨fun has => ⟨F.representsAt_target_mono hm.left has, F.representsAt_target_mono hm.right has⟩,
      fun ⟨ha, hb⟩ => F.representsAt_meet hm (C.copy_le hs) (C.keep_le hs)
        (F.local_mono s.property a.local_input) ha hb⟩
  refine (F.idealAt_eq_of_tests (r := a.scope) ?_).trans hJ
  intro s hs
  exact (split q y s hs).trans ((and_congr (copiedAxis s hs) (keptAxis s hs)).trans
    ((and_congr (orig (C.copy_le hs)) (orig (C.keep_le hs))).symm.trans (split e x s hs).symm))

/-- Even equality after rotating one of two copies would give a common
representative on the root. This uses the actual equality at the
original diagram, and works at every refinement of the two packets. -/
theorem apart (equivariant : F.Equivariant) (spin : ∀ g r, d (Motion.spin t g) r = r)
    (hx : F.AtData a.input a.rank p a.scope.val x)
    (miss : ∀ e ≤ p, ¬ a.ReplacementAt root e x) {i j : A} (hne : i ≠ j)
    (hi : q ≤ C.packet p i) (hj : q ≤ C.packet p j) (k : Rotation h) :
    ¬ (system (Motion.sumProductAction B d)).atomic.EqF (q, a.scope.val) (k +ᵥ C.copyName i x) (C.copyName j x) := by
  obtain ⟨e, hep, ti⟩ := C.transfer i hi
  obtain ⟨v, hvp, tj⟩ := C.transfer j hj
  have ai := C.copy_adm equivariant i ti (F.atData_mono hep hx)
  have aj := C.copy_adm equivariant j tj (F.atData_mono hvp hx)
  have mi := C.copy_misses equivariant j tj hx.1 (miss v hvp)
  have hm := C.pair hne.symm
  intro eq
  have bad := F.representsAt_of_local_eq hm (C.source_le j) (C.source_le i) C.input_root aj
    (copy_spin_local equivariant spin ai.1 k) ⟨q, principal_self q, (system (Motion.sumProductAction B d)).atomic.eq_symm eq⟩
  exact mi ((F.representsAt_incl_iff (C.source_le j) hm.left aj.1).mp bad)

/-- The independent moved restrictions realize any requested finite
number of different copy positions at a common data refinement. -/
theorem finite_packet [Uncountable A] (p : SumData h t B) (n : ℕ) :
    ∃ q ≤ p, ∃ f : Fin n ↪ A, ∀ i, q ≤ C.packet p (f i) := by
  classical
  have ind := F.independent_copies C.source_root C.move C.fixes
    (fun _ _ hne => (C.pair hne).overlap) p
  obtain ⟨q, hq, s, hs, hit⟩ := ind.extend (le_cut _ _ _) n
  let e : Fin n ≃ s := (finCongr (by simpa only [Fintype.card_coe] using hs.symm)).trans
    (Fintype.equivFin s).symm
  exact ⟨q, hq, e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
    fun i => hit _ (e i).property⟩

include C in
/-- The point-counting part of Lemma 5 needs no stabilizer comparison.
The test of distinctness persists at all stronger data conditions. -/
theorem finite_names [Uncountable A] (equivariant : F.Equivariant)
    (spin : ∀ g r, d (Motion.spin t g) r = r)
    (hx : F.AtData a.input a.rank p a.scope.val x) (miss : ∀ e ≤ p, ¬ a.ReplacementAt root e x)
    (n : ℕ) :
    ∃ q ≤ p, ∃ y : Fin n → (system (Motion.sumProductAction B d)).Name, (∀ i, F.AtData a.input a.rank q a.scope.val (y i)) ∧
      ∀ e ≤ q, ∀ i j, i ≠ j → ¬ (system (Motion.sumProductAction B d)).atomic.EqF (e, a.scope.val) (y i) (y j) := by
  obtain ⟨q, hq, f, hit⟩ := finite_packet C p n
  refine ⟨q, hq, fun i => C.copyName (f i) x, fun i => ?_, ?_⟩
  · obtain ⟨e, he, tr⟩ := C.transfer (f i) (hit i)
    exact F.atData_incl (C.source_le (f i))
      (atData_of_principal (C.copy_adm equivariant (f i) tr (F.atData_mono he hx)))
  · intro e he i j ne
    simpa only [zero_vadd] using C.apart equivariant spin hx miss
      (fun h => ne (f.injective h)) (he.trans (hit i)) (he.trans (hit j)) 0

end CopySide

end

end Halving.Codes.Row
