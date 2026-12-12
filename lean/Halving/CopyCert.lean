/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5 and §6.2, Lemma 6.
Marker copies preserve the stabilizer, and index copies of fixed points are fixed. -/

import Halving.CopyCertCore
import Halving.ConditionParity

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.ConditionCodes

namespace Halving.Codes.Row

noncomputable section

universe u w z

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  {a : Row F R m}

variable {p q : SumData h t B} {x : (system (Motion.sumProductAction B d)).Name}
  {H : Set a.K}

/-- As in §6, fixing the action of the persistent sites fixes the
action of any unpinned rotation divisible by the marked level. -/
private theorem fixed_of_core (hx : a.Live H p x) (fixed : ∀ k : a.K, a.Equal p (k +ᵥ x) x)
    {g : Rotation h} (hg : g ∈ rotationGroup h Lᶜ m) :
    (system (Motion.sumProductAction B d)).atomic.EqF (p, a.scope.val) (g +ᵥ x) x := by
  obtain ⟨Y, hY⟩ := (hx p le_rfl).1
  let V := a.facts p
  let exists_low := a.ref.base a.place
  let k : a.K := ⟨restrict (R.core a.J) g, restrict_mem_rotationGroup hg⟩
  let := V.action exists_low
  have repG : (a.names p).Represents a.scope (g +ᵥ x) (k +ᵥ Y) :=
    V.descend exists_low hg a.low hY
  have repK : (a.names p).Represents a.scope (k +ᵥ x) (k +ᵥ Y) :=
    V.invisible.rotated_rep exists_low a.low k.val (R.sub exists_low k.property) hY
  exact (system (Motion.sumProductAction B d)).atomic.eq_trans
    (eqF_of_principal (repG.eq repK)) (a.eq_plain (fixed k))

namespace CopySide

variable {A : Type w} {root : D} (C : CopySide a A root)

/-- A placed name lies in the same stabilizer class whenever the tested
rotations of the copy pull back to the indicated tests of the original. -/
private theorem live_copy (equivariant : F.Equivariant)
    (spin : ∀ g r, d (Motion.spin t g) r = r)
    (hx : a.Live H p x) (miss : Misses (a.ReplacementAt root) p x)
    (i : A) (hi : q ≤ C.packet p i)
    (rot : ∀ k : a.K, ∃ g : Rotation h,
      Motion.reindex (C.move i).permI (C.move i).levelI g = k.val ∧
      ∀ e ≤ p, (system (Motion.sumProductAction B d)).atomic.EqF (e, a.scope.val) (g +ᵥ x) x ↔ k ∈ H) :
    a.Live H q (C.copyName i x) := by
  let Sys := system (Motion.sumProductAction B d)
  obtain ⟨ha, hJ, stable, _⟩ := (a.live_iff H).mp hx
  intro v hv
  obtain ⟨e, hep, tr⟩ := C.transfer i (hv.trans hi)
  have hxe := F.atData_mono hep ha
  have adm := C.copy_adm equivariant i tr hxe
  have data := F.atData_incl (C.source_le i) (atData_of_principal adm)
  have admScope := data.adm (principal_self v)
  have ideal := C.copy_ideal equivariant i tr hxe ((stable e hep).trans hJ) (miss e hep) adm
  refine ⟨LocalNames.Represents.of_ideal
    ((F.idealAt_eq_principal a.local_input a.cone (r := a.scope) data).symm.trans ideal), ?_⟩
  intro k
  obtain ⟨g, he, test⟩ := rot k
  have equiv := F.eq_iff_of_trace equivariant tr (copy_spin_local equivariant spin ha.1 g) ha.1
  rw [push_name, he] at equiv
  have atScope := F.first_iff (F := principal v)
    (F.stable_eq (copy_spin_local equivariant spin adm.1 k.val) adm.1) (C.source_le i)
  have eqFirst {r : D} {y z : Sys.Name} {w : SumData h t B} :
      EqFirst Sys (principal w) r y z ↔ Sys.atomic.EqF (w, r) y z :=
    ⟨eqF_of_principal, fun eq => ⟨w, principal_self w, eq⟩⟩
  exact (a.eq_iff (a.adm_spin admScope k) admScope).trans
    (eqFirst.symm.trans (atScope.trans (equiv.symm.trans (eqFirst.trans (test e hep)))))

include C in
/-- Lemma 5 in its condition form, with distinct orbits at every
refinement of a common stronger condition. -/
theorem orbit_copies [Uncountable A] (b : Cut ↪ B)
    (equivariant : F.Equivariant) (spin : ∀ g r, d (Motion.spin t g) r = r)
    (hx : a.Live H p x) (miss : Misses (a.ReplacementAt root) p x)
    (rot : ∀ i (k : a.K), ∃ g : Rotation h,
      Motion.reindex (C.move i).permI (C.move i).levelI g = k.val ∧
      ∀ e ≤ p, (system (Motion.sumProductAction B d)).atomic.EqF (e, a.scope.val) (g +ᵥ x) x ↔ k ∈ H)
    (n : ℕ) : (a.codes b H).Copies p n := by
  have ha := ((a.live_iff H).mp hx).1
  obtain ⟨q, hq, f, hit⟩ := C.finite_packet p n
  refine ⟨q, hq, fun i => C.copyName (f i) x,
    fun i => C.live_copy equivariant spin hx miss _ (hit i) (rot (f i)), ?_⟩
  intro e he i j ne k eq
  exact C.apart equivariant spin ha miss
    (fun hh => ne (f.injective hh)) (he.trans (hit i)) (he.trans (hit j)) k.val (a.eq_plain eq)

end CopySide

namespace ReplacementGeometry

variable {A₀ : Type w} {A₁ : Type z} (C : ReplacementGeometry a A₀ A₁)

/-- If both replacements worked, intersection would descend to the
old support and then represent the point on the marked diagram. -/
theorem proper_tests (hx : a.Live H p x)
    (hi : a.ReplacementAt C.indicesRoot p x) (hm : a.ReplacementAt C.markersRoot p x) : False := by
  have old := F.representsAt_meet C.meets C.indices.source_root C.markers.source_root C.local_old hi hm
  have atBase := F.representsAt_target_mono C.base_le old
  let s : Set.Iic base := ⟨base, le_rfl⟩
  have hs : a.scope ≤ s := a.scope.property
  have mem := (F.representsAt_iff_idealAt hs).mp atBase
  exact C.proper (((a.live_iff H).mp hx).2.1 ▸ mem)

include C in
/-- Changing only markers leaves the rotation at each index unchanged. -/
theorem marker_copies [Uncountable A₁] (b : Cut ↪ B)
    (hx : a.Live H p x) (miss : Misses (a.ReplacementAt C.markersRoot) p x)
    (n : ℕ) : (a.codes b H).Copies p n := by
  refine C.markers.orbit_copies b C.equivariant C.spin hx miss (fun i k => ?_) n
  refine ⟨k.val, ?_, fun e he => ((a.live_iff H).mp hx).2.2.2 e he k⟩
  have identity (f : Equiv.Perm I) (hf : ∀ j, h (f j) = h j) (eq : f = 1) :
      Motion.reindex f hf k.val = k.val := by
    subst f
    exact Motion.reindex_one hf k.val
  exact identity _ _ (C.keeps_indices i)

include C in
/-- The inverse index permutation still fixes every pin. Its pullback
of a tested rotation is invisible at the marked level, so fixedness
on the persistent sites gives the required equality. -/
theorem index_copies [Uncountable A₀] (b : Cut ↪ B)
    (hx : a.Live H p x) (miss : Misses (a.ReplacementAt C.indicesRoot) p x)
    (fixed : ∀ k : a.K, a.Equal p (k +ᵥ x) x) (n : ℕ) : (a.codes b H).Copies p n := by
  refine C.indices.orbit_copies b C.equivariant C.spin hx miss (fun i k => ?_) n
  let g := C.indices.move i
  have keep (j : I) : g.permI j ∈ Lᶜ ↔ j ∈ Lᶜ := by
    apply not_congr
    constructor
    · intro hj
      exact (g.permI.injective (C.pins i (g.permI j) hj)) ▸ hj
    · intro hj
      rwa [C.pins i j hj]
  let equiv := reindexRotationGroup g.permI g.levelI keep m
  let k' : rotationGroup h Lᶜ m := ⟨k.val, R.sub (a.ref.base a.place) k.property⟩
  let a' := equiv.symm k'
  refine ⟨a'.val, congrArg Subtype.val (equiv.apply_symm_apply k'), ?_⟩
  intro e he
  have mem := (((a.live_iff H).mp hx).2.2.2 p le_rfl k).mp (a.eq_plain (fixed k))
  have eq := (system (Motion.sumProductAction B d)).atomic.eq_mono
    (show (e, a.scope.val) ≤ (p, a.scope.val) from ⟨he, le_rfl⟩) (fixed_of_core hx fixed a'.property)
  exact ⟨fun _ => mem, fun _ => eq⟩

/-- The two replacement tests used by the finite multiplicity argument
are tests on the actual old index and old marker positions. -/
def replacementTests [Uncountable A₀] [Uncountable A₁] (b : Cut ↪ B) (H : Set a.K) :
    (a.codes b H).ReplacementTests where
  indices := a.ReplacementAt C.indicesRoot
  markers := a.ReplacementAt C.markersRoot
  markers_mono := F.representsAt_mono_data
  proper := C.proper_tests
  copy_markers := C.marker_copies b
  copy_indices := C.index_copies b

end ReplacementGeometry

end

end Halving.Codes.Row
