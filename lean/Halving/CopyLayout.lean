/- Paper reference: Halving-and-doubling.latex, §§5.2 and 6.1, Lemma 5.
The rectangular ideal supplies the two insertion requests at the marked pair. -/

import Halving.ChartRow
import Halving.CopyCertGeometry
import Halving.CopyingPlacing
import Halving.DiagramsDensity
import Halving.DiagramsExistence
import Halving.DiagramsPrefix
import Halving.LocalityConcrete

open scoped Cardinal

namespace Halving.Diagrams.Levels

open Halving.Codes Halving.Copying Halving.Locality Halving.Support

noncomputable section

variable {C : Levels.{0}} {I S A B : Type} {h : I → ℕ} {t : S → ℕ}

/-- Combine the label intersections on the two sides of a diagram pair. -/
private theorem meets_pair {r s w : C.Pair h t} (sr : s ≤ r) (wr : w ≤ r)
    (hi : Condition.labels s.1 ∩ Condition.labels w.1 ⊆ Condition.labels r.1)
    (hs : Condition.labels s.2 ∩ Condition.labels w.2 ⊆ Condition.labels r.2) :
    Meets C.labels r s w := by
  refine ⟨sr, wr, ?_⟩
  rintro (i | j) ⟨a, b⟩
  · exact (C.inl_mem_labels r i).mpr
      (hi ⟨(C.inl_mem_labels s i).mp a, (C.inl_mem_labels w i).mp b⟩)
  · exact (C.inr_mem_labels r j).mpr
      (hs ⟨(C.inr_mem_labels s j).mp a, (C.inr_mem_labels w j).mp b⟩)

private theorem meets_axes {s w : C.Pair h t} (hi : w.1 ≤ s.1) (hs : s.2 ≤ w.2) :
    Meets C.labels (s.1, w.2) s w :=
  meets_pair ⟨le_rfl, hs⟩ ⟨hi, le_rfl⟩ Set.inter_subset_left Set.inter_subset_right

private theorem meets_swap {D : Type} [PartialOrder D] {K : Type} {lab : D → Set K}
    {r s w : D} (meet : Locality.Meets lab r s w) : Locality.Meets lab r w s :=
  ⟨meet.right, meet.left, fun _ hx => meet.overlap ⟨hx.2, hx.1⟩⟩

private theorem sub_at {r q : C.Diagram h} {a : C.Arrow r.level} (ha : r.sub a = q)
    (b : C.Arrow q.level) :
    r.sub (C.front a.val (Eq.mp (congrArg C.Arrow (show q.level = a.dst from
      (congrArg Diagram.level ha).symm)) b)) = q.sub b := by
  subst q
  exact (r.sub_sub a b).symm

/-- Apply the copy clause of the diagram lemma to an arrow at the marked
position. The composite with the distinguished drop is the old position. -/
private def probesAt (laws : C.DiagramLaws A) {r q : C.Diagram h} (rq : r ≤ q)
    {n : ℕ} (qn : q.level = n + 1) (e : C.Hom (n + 1) n)
    (U : Set (C.Arrow r.level)) (ne : U.Nonempty)
    (lower : IsLowerSet U) (dir : DirectedOn (· ≤ ·) U)
    (bound : ∀ x ∈ U, x ≤ r.locate q) (loop : ∀ x ∈ U, x.dst = r.level) :
    {P : Probes r A // P.a = r.locate q ∧
      r.sub P.b = q.sub ⟨n, qn.symm ▸ e⟩ ∧ P.U = U} := by
  have hq := Diagram.sub_locate rq
  generalize r.locate q = a at hq bound ⊢
  rcases a with ⟨k, a⟩
  have ak : k = n + 1 := (congrArg Diagram.level hq).trans qn
  subst k
  let copies := laws.copies a e U ne dir lower bound loop
  refine ⟨{
    a := ⟨n + 1, a⟩
    b := ⟨n, C.mul a e⟩
    ab := ⟨e, rfl⟩
    U := U
    loop := copies.choose
    fix := copies.choose_spec.2.1
    profile := copies.choose_spec.2.2.1
    outside := copies.choose_spec.2.2.2.1
    pairs := copies.choose_spec.2.2.2.2 }, rfl, ?_, rfl⟩
  have cast_arrow : Eq.mp (congrArg C.Arrow (show q.level = n + 1 from
      (congrArg Diagram.level hq).symm)) (⟨n, qn.symm ▸ e⟩ : C.Arrow q.level) =
      (⟨n, e⟩ : C.Arrow (n + 1)) := by
    rcases q with ⟨qLevel, lab, inj, grade⟩
    change qLevel = n + 1 at qn
    subst qLevel
    rfl
  have eq := sub_at hq (⟨n, qn.symm ▸ e⟩ : C.Arrow q.level)
  rw [cast_arrow] at eq
  exact eq

namespace Step

variable {e : ∀ k, C.Hom (k + 1) k} (z : Step h t e)

private abbrev components := C.diagrams z.q z.qI_ne z.qS_ne

private theorem components_val (s : Set.Iic z.q) :
    (((z.components s).1, (z.components s).2) : C.Pair h t) = s.val :=
  C.diagrams_coe z.q z.qI_ne z.qS_ne s

private abbrev chart (r : Set.Iic z.q) := C.prefixChart z.q z.qI_ne z.qS_ne r

private theorem components_le {r s : Set.Iic z.q} (rs : r ≤ s) :
    z.components r ≤ z.components s :=
  (C.diagrams_le z.q z.qI_ne z.qS_ne r s).mp rs

/-- The position with the first coordinate of `s` and the second of `r`. -/
private def indexAxis (r s : Set.Iic z.q) : Set.Iic z.q :=
  ⟨(s.val.1, r.val.2), s.property.1, r.property.2⟩

/-- The position with the second coordinate of `s` and the first of `r`. -/
private def markerAxis (r s : Set.Iic z.q) : Set.Iic z.q :=
  ⟨(r.val.1, s.val.2), r.property.1, s.property.2⟩

private theorem indexAxis_le {r s : Set.Iic z.q} (rs : r ≤ s) :
    r ≤ z.indexAxis r s := ⟨rs.1, le_rfl⟩

private theorem markerAxis_le {r s : Set.Iic z.q} (rs : r ≤ s) :
    r ≤ z.markerAxis r s := ⟨le_rfl, rs.2⟩

/-- The two axis tests are the projections of the rectangle (4). -/
private theorem indexAxis_mem {J : Set (Set.Iic z.q)} (lower : IsLowerSet J)
    {r s : Set.Iic z.q} (rs : r ≤ s) :
    ((z.chart r).coord s).1 ∈ (z.chart r).left J ↔ z.indexAxis r s ∈ J := by
  constructor
  · rintro ⟨w, hw, rw', eq⟩
    have rs' := z.components_le rs
    have rw'' := z.components_le rw'
    have hsw : (z.components s).1 ≤ (z.components w).1 :=
      (Diagram.locate_order rs'.1 rw''.1).mpr eq.ge
    have i : s.val.1 ≤ w.val.1 := by
      rw [← z.components_val s, ← z.components_val w]
      exact WithTop.coe_le_coe.mpr hsw
    exact lower (show z.indexAxis r s ≤ w from ⟨i, rw'.2⟩) hw
  · intro hs
    exact ⟨z.indexAxis r s, hs, z.indexAxis_le rs, rfl⟩

private theorem markerAxis_mem {J : Set (Set.Iic z.q)} (lower : IsLowerSet J)
    {r s : Set.Iic z.q} (rs : r ≤ s) :
    ((z.chart r).coord s).2 ∈ (z.chart r).right J ↔ z.markerAxis r s ∈ J := by
  constructor
  · rintro ⟨w, hw, rw', eq⟩
    have rs' := z.components_le rs
    have rw'' := z.components_le rw'
    have hsw : (z.components s).2 ≤ (z.components w).2 :=
      (Diagram.locate_order rs'.2 rw''.2).mpr eq.ge
    have j : s.val.2 ≤ w.val.2 := by
      rw [← z.components_val s, ← z.components_val w]
      exact WithTop.coe_le_coe.mpr hsw
    exact lower (show z.markerAxis r s ≤ w from ⟨rw'.1, j⟩) hw
  · intro hs
    exact ⟨z.markerAxis r s, hs, z.markerAxis_le rs, rfl⟩

private abbrev indicesRoot (r : Set.Iic z.q) : C.Pair h t := (z.p.1, r.val.2)
private abbrev markersRoot (r : Set.Iic z.q) : C.Pair h t := (r.val.1, z.p.2)

private theorem indicesRoot_le (r : Set.Iic z.q) : z.indicesRoot r ≤ z.p :=
  ⟨le_rfl, r.property.2.trans z.le.2⟩

private theorem markersRoot_le (r : Set.Iic z.q) : z.markersRoot r ≤ z.p :=
  ⟨r.property.1.trans z.le.1, le_rfl⟩

variable (laws : C.DiagramLaws A) (small : C.SmallArrows 𝔠) (hi : Supplies h) (hs : Supplies t)
  (B) {L : Set I} {hLq : L ⊆ indices (C.labels z.q)} {m : ℕ}

local notation "F" => C.localGeometry B small laws.merges hi hs

variable (a : Row (B := B) (d := C.onD h t) (C.localGeometry B small laws.merges hi hs)
    (coneLayout z.q z.qI_ne z.qS_ne hLq) m)

variable (minimum : z.IsMinimumScope a.J a.scope)
  (lower : IsLowerSet a.J) (dir : DirectedOn (· ≤ ·) a.J)

private def indexProbes :
    {P : Probes (z.components a.scope).1 A // P.a = (z.chart a.scope).a ∧
      (z.components a.scope).1.sub P.b = z.pI ∧ P.U = (z.chart a.scope).left a.J} := by
  obtain ⟨ne, lo, di⟩ := (z.chart a.scope).left_ideal minimum.mem lower dir
  apply probesAt laws (z.components_le (show a.scope ≤ ⊤ from le_top)).1 rfl (e z.n) _ ne lo di
    (z.chart a.scope).left_bound
  rintro _ ⟨s, hs', rs, rfl⟩
  exact (C.prefix_targets z.q z.qI_ne z.qS_ne rs).1.trans (minimum.levels_above hs' rs).1

private def markerProbes :
    {P : Probes (z.components a.scope).2 A // P.a = (z.chart a.scope).b ∧
      (z.components a.scope).2.sub P.b = z.pS ∧ P.U = (z.chart a.scope).right a.J} := by
  obtain ⟨ne, lo, di⟩ := (z.chart a.scope).right_ideal minimum.mem lower dir
  apply probesAt laws (z.components_le (show a.scope ≤ ⊤ from le_top)).2 rfl (e z.n) _ ne lo di
    (z.chart a.scope).right_bound
  rintro _ ⟨s, hs', rs, rfl⟩
  exact (C.prefix_targets z.q z.qI_ne z.qS_ne rs).2.trans (minimum.levels_above hs' rs).2

/-- Relabel the index diagram using the first trace of the ideal.
The marker coordinate stays fixed at the source and along the tests. -/
private def copyIndices (local_old : (F).Local z.p a.input)
    (hL : L ⊆ indices (C.labels z.p)) :
    {side : Row.CopySide a A (z.indicesRoot a.scope) //
      ∀ i x, x ∈ L → (side.move i).permI x = x} := by
  obtain ⟨P, marked, old, profile⟩ := indexProbes B z laws small hi hs a minimum lower dir
  let M := P.relabelling small (fun i => hi (h i))
  have scope : ((z.components a.scope).1 : C.Condition h) = a.scope.val.1 :=
    congrArg Prod.fst (z.components_val a.scope)
  have placed (i : A) (y : C.Condition t) :
      (F).onD (M.indexMotion t i) (a.scope.val.1, y) = ((P.copy i : C.Condition h), y) := by
    rw [← scope]
    exact M.index_move i y
  have source_le (i : A) : a.scope.val.1 ≤ (P.copy i : C.Condition h) := by
    rw [← scope]
    exact WithTop.coe_le_coe.mpr ((z.components a.scope).1.le_sub _)
  have copy_le (i : A) : (P.copy i : C.Condition h) ≤ z.p.1 := by
    change (P.copy i : C.Condition h) ≤ (z.pI : C.Condition h)
    rw [← old]
    exact WithTop.coe_le_coe.mpr (P.common i)
  have target {s : Set.Iic z.q} (rs : a.scope ≤ s) :
      ((z.components a.scope).1.sub ((z.chart a.scope).coord s).1 : C.Condition h) = s.val.1 :=
    (congrArg WithTop.some (Diagram.sub_locate (z.components_le rs).1)).trans
      (congrArg Prod.fst (z.components_val s))
  have accept {s : Set.Iic z.q} (rs : a.scope ≤ s) :
      ((z.chart a.scope).coord s).1 ∈ P.U ↔ z.indexAxis a.scope s ∈ a.J := by
    rw [profile]
    exact z.indexAxis_mem lower rs
  refine ⟨{
    copyAxis := z.indexAxis a.scope
    keepAxis := z.markerAxis a.scope
    copy_le := z.indexAxis_le
    keep_le := z.markerAxis_le
    combine := fun {s} rs => meets_axes (s := (s.val.1, a.scope.val.2))
      (w := (a.scope.val.1, s.val.2)) rs.1 rs.2
    source_root := ⟨a.scope.property.1.trans z.le.1, le_rfl⟩
    input_root := (F).local_mono (z.indicesRoot_le a.scope) local_old
    move := M.indexMotion t
    source_le := ?_
    fixes := ?_
    kept := ?_
    allowed := ?_
    forbidden := ?_
    pair := ?_ }, ?_⟩
  · intro i
    rw [show a.scope.val = (a.scope.val.1, a.scope.val.2) from rfl, placed]
    exact ⟨source_le i, le_rfl⟩
  · intro i
    change M.indexMotion t i ∈ Fix h t (C.labels ((z.pI : C.Condition h), a.scope.val.2))
    rw [← old]
    exact M.index_fix i a.scope.val.2
  · intro i s rs
    change Meets C.labels ((F).onD (M.indexMotion t i) (a.scope.val.1, s.val.2))
      ((F).onD (M.indexMotion t i) (a.scope.val.1, a.scope.val.2)) (a.scope.val.1, s.val.2)
    rw [placed, placed]
    exact meets_axes (s := ((P.copy i : C.Condition h), a.scope.val.2))
      (w := (a.scope.val.1, s.val.2)) (source_le i) rs.2
  · intro i s rs ok
    change ((s.val.1, a.scope.val.2) : C.Pair h t) ≤ (F).onD (M.indexMotion t i) (a.scope.val.1, a.scope.val.2)
    rw [placed]
    exact ⟨P.layout.allowed i _ ⟨_, (accept rs).mpr ok, target rs⟩, le_rfl⟩
  · intro i s rs bad
    change Meets C.labels (z.indicesRoot a.scope)
      ((F).onD (M.indexMotion t i) (a.scope.val.1, a.scope.val.2)) (s.val.1, a.scope.val.2)
    rw [placed]
    apply meets_pair (r := z.indicesRoot a.scope) (s := ((P.copy i : C.Condition h), a.scope.val.2))
      (w := (s.val.1, a.scope.val.2)) ⟨copy_le i, le_rfl⟩ ⟨s.property.1.trans z.le.1, le_rfl⟩
    · have bound : ((z.chart a.scope).coord s).1 ≤ P.a := marked ▸ ((z.chart a.scope).bounded rs).1
      have joint := P.outside i _ bound (fun hx => bad ((accept rs).mp hx))
      change (P.copy i).labels ∩ Condition.labels s.val.1 ⊆ z.pI.labels
      rw [← target rs, Condition.labels_coe, (z.components a.scope).1.sub_inter joint.symm, old]
    · exact Set.inter_subset_left
  · intro i j ne
    change Meets C.labels (z.indicesRoot a.scope) ((F).onD (M.indexMotion t i) (a.scope.val.1, a.scope.val.2))
      ((F).onD (M.indexMotion t j) (a.scope.val.1, a.scope.val.2))
    rw [placed, placed]
    refine ⟨⟨copy_le i, le_rfl⟩, ⟨copy_le j, le_rfl⟩, ?_⟩
    change _ ⊆ C.labels ((z.pI : C.Condition h), a.scope.val.2)
    rw [← old]
    exact P.index_overlap ne a.scope.val.2
  · intro i x hx
    change M.perm i x = x
    apply M.fixes i
    rw [old]
    exact (C.inl_mem_labels z.p x).mp (hL hx)

/-- Relabel the marker diagram using the second trace of the ideal.
The relabelling is the identity on the index pool. -/
private def copyMarkers (local_old : (F).Local z.p a.input) :
    {side : Row.CopySide a A (z.markersRoot a.scope) //
      ∀ i, (side.move i).permI = 1} := by
  obtain ⟨P, marked, old, profile⟩ := markerProbes B z laws small hi hs a minimum lower dir
  let M := P.relabelling small (fun j => hs (t j))
  have scope : ((z.components a.scope).2 : C.Condition t) = a.scope.val.2 :=
    congrArg Prod.snd (z.components_val a.scope)
  have placed (i : A) (x : C.Condition h) :
      (F).onD (M.markerMotion h i) (x, a.scope.val.2) = (x, (P.copy i : C.Condition t)) := by
    rw [← scope]
    exact M.marker_move i x
  have source_le (i : A) : a.scope.val.2 ≤ (P.copy i : C.Condition t) := by
    rw [← scope]
    exact WithTop.coe_le_coe.mpr ((z.components a.scope).2.le_sub _)
  have copy_le (i : A) : (P.copy i : C.Condition t) ≤ z.p.2 := by
    change (P.copy i : C.Condition t) ≤ (z.pS : C.Condition t)
    rw [← old]
    exact WithTop.coe_le_coe.mpr (P.common i)
  have target {s : Set.Iic z.q} (rs : a.scope ≤ s) :
      ((z.components a.scope).2.sub ((z.chart a.scope).coord s).2 : C.Condition t) = s.val.2 :=
    (congrArg WithTop.some (Diagram.sub_locate (z.components_le rs).2)).trans
      (congrArg Prod.snd (z.components_val s))
  have accept {s : Set.Iic z.q} (rs : a.scope ≤ s) :
      ((z.chart a.scope).coord s).2 ∈ P.U ↔ z.markerAxis a.scope s ∈ a.J := by
    rw [profile]
    exact z.markerAxis_mem lower rs
  refine ⟨{
    copyAxis := z.markerAxis a.scope
    keepAxis := z.indexAxis a.scope
    copy_le := z.markerAxis_le
    keep_le := z.indexAxis_le
    combine := fun {s} rs => meets_swap (meets_axes (s := (s.val.1, a.scope.val.2))
      (w := (a.scope.val.1, s.val.2)) rs.1 rs.2)
    source_root := ⟨le_rfl, a.scope.property.2.trans z.le.2⟩
    input_root := (F).local_mono (z.markersRoot_le a.scope) local_old
    move := M.markerMotion h
    source_le := ?_
    fixes := ?_
    kept := ?_
    allowed := ?_
    forbidden := ?_
    pair := ?_ }, fun _ => rfl⟩
  · intro i
    rw [show a.scope.val = (a.scope.val.1, a.scope.val.2) from rfl, placed]
    exact ⟨le_rfl, source_le i⟩
  · intro i
    change M.markerMotion h i ∈ Fix h t (C.labels (a.scope.val.1, (z.pS : C.Condition t)))
    rw [← old]
    exact M.marker_fix i a.scope.val.1
  · intro i s rs
    change Meets C.labels ((F).onD (M.markerMotion h i) (s.val.1, a.scope.val.2))
      ((F).onD (M.markerMotion h i) (a.scope.val.1, a.scope.val.2)) (s.val.1, a.scope.val.2)
    rw [placed, placed]
    exact meets_swap (meets_axes (s := (s.val.1, a.scope.val.2))
      (w := (a.scope.val.1, (P.copy i : C.Condition t))) rs.1 (source_le i))
  · intro i s rs ok
    change ((a.scope.val.1, s.val.2) : C.Pair h t) ≤
      (F).onD (M.markerMotion h i) (a.scope.val.1, a.scope.val.2)
    rw [placed]
    exact ⟨le_rfl, P.layout.allowed i _ ⟨_, (accept rs).mpr ok, target rs⟩⟩
  · intro i s rs bad
    change Meets C.labels (z.markersRoot a.scope)
      ((F).onD (M.markerMotion h i) (a.scope.val.1, a.scope.val.2)) (a.scope.val.1, s.val.2)
    rw [placed]
    apply meets_pair (r := z.markersRoot a.scope) (s := (a.scope.val.1, (P.copy i : C.Condition t)))
      (w := (a.scope.val.1, s.val.2)) ⟨le_rfl, copy_le i⟩ ⟨le_rfl, s.property.2.trans z.le.2⟩
    · exact Set.inter_subset_left
    · have bound : ((z.chart a.scope).coord s).2 ≤ P.a := marked ▸ ((z.chart a.scope).bounded rs).2
      have joint := P.outside i _ bound (fun hx => bad ((accept rs).mp hx))
      change (P.copy i).labels ∩ Condition.labels s.val.2 ⊆ z.pS.labels
      rw [← target rs, Condition.labels_coe, (z.components a.scope).2.sub_inter joint.symm, old]
  · intro i j ne
    change Meets C.labels (z.markersRoot a.scope) ((F).onD (M.markerMotion h i) (a.scope.val.1, a.scope.val.2))
      ((F).onD (M.markerMotion h j) (a.scope.val.1, a.scope.val.2))
    rw [placed, placed]
    refine ⟨⟨le_rfl, copy_le i⟩, ⟨le_rfl, copy_le j⟩, ?_⟩
    change _ ⊆ C.labels (a.scope.val.1, (z.pS : C.Condition t))
    rw [← old]
    exact P.marker_overlap ne a.scope.val.1

/-- Both copy families in Lemma 5 are determined by the directed ideal at
a minimum scope. The roots replace one coordinate by its position at `p`. -/
def replacementGeometry (hL : L ⊆ indices (C.labels z.p))
    (local_old : (F).Local z.p a.input) (minimum : z.IsMinimumScope a.J a.scope)
    (lower : IsLowerSet a.J) (dir : DirectedOn (· ≤ ·) a.J)
    (proper : (⊤ : Set.Iic z.q) ∉ a.J) : a.ReplacementGeometry A A := by
  let copyI := copyIndices B z laws small hi hs a minimum lower dir local_old hL
  let copyS := copyMarkers B z laws small hi hs a minimum lower dir local_old
  exact {
    old := z.p
    base_le := z.le
    local_old := local_old
    indicesRoot := z.indicesRoot a.scope
    markersRoot := z.markersRoot a.scope
    meets := meets_axes (s := z.indicesRoot a.scope) (w := z.markersRoot a.scope)
      (a.scope.property.1.trans z.le.1) (a.scope.property.2.trans z.le.2)
    indices := copyI.val
    markers := copyS.val
    pins := copyI.property
    keeps_indices := copyS.property
    proper := proper
    equivariant := C.localGeometry_equivariant B small laws.merges hi hs
    spin := C.spin_diagram }

end Step

end
end Halving.Diagrams.Levels
