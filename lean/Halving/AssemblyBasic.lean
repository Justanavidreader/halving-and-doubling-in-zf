/- Paper reference: Halving-and-doubling.latex, §7.
Literal children of an input name give a small family representing local edges. -/

import Halving.Graph

/-!
# A small family representing a rule on arbitrary HS names

We only need pairs of literal children of the input name. An edge with
arbitrary names as endpoints can be represented by such a pair after
strengthening twice. This avoids any smallness assumption on the domain
of the rule, and the stabilizer of the input moves the list of children
into itself.
-/

open OAI.PartitionConsistency.SetForcingNames

namespace Halving.Forcing

universe u v w
variable {P : Type w} [PartialOrder P] {Γ : Type v} [Group Γ]
  {S : SymmetricSystem.{u} P Γ}

/-- A directed relation defined locally on HS names. At this stage the
relation need not be a matching or even be total. -/
structure NameEdges (X : S.Name) where
  edge : P → S.Name → S.Name → Prop
  support : Subgroup Γ
  small : support ∈ S.filter
  fixed : ∀ g ∈ support, g • X = X
  mono : ∀ {p q x y}, q ≤ p → edge p x y → edge q x y
  congr : ∀ {p x y a b}, S.atomic.EqF p x a → S.atomic.EqF p y b → edge p x y → edge p a b
  move : ∀ g ∈ support, ∀ {p x y}, edge p x y → edge (S.move g p) (g • x) (g • y)

namespace NameEdges

noncomputable section

variable {X : S.Name} (A : NameEdges X)

private def child (X : S.Name) (i : Edges X.raw) : S.Name := X.child i.property

private theorem child_move {g : Γ} (hX : g • X = X) (i : Edges X.raw) :
    ∃ j : Edges X.raw, child X j = g • child X i := by
  have h := S.entry_permute g X i
  rw [hX] at h
  exact h

/-- A condition together with two children witnessing an edge of the rule.
The membership tests exclude edges extraneous to the input set. -/
private def Entries :=
  {a : P × Edges X.raw × Edges X.raw //
    S.atomic.MemF a.1 (child X a.2.1) X ∧
    S.atomic.MemF a.1 (child X a.2.2) X ∧ A.edge a.1 (child X a.2.1) (child X a.2.2)}

private instance : Small.{u} (Entries A) := by
  let := S.small_conditions
  unfold Entries
  infer_instance

private theorem entries_move (g : Γ) (hg : g ∈ A.support) (i : Entries A) :
    ∃ j : Entries A, child X j.val.2.1 = g • child X i.val.2.1 ∧
      child X j.val.2.2 = g • child X i.val.2.2 ∧ j.val.1 = S.move g i.val.1 := by
  obtain ⟨a, ha⟩ := child_move (A.fixed g hg) i.val.2.1
  obtain ⟨b, hb⟩ := child_move (A.fixed g hg) i.val.2.2
  refine ⟨⟨(S.move g i.val.1, a, b), ?_⟩, ha, hb, rfl⟩
  have hmem (x : S.Name) (hx : S.atomic.MemF i.val.1 x X) :
      S.atomic.MemF (S.move g i.val.1) (g • x) X := by
    simpa only [A.fixed g hg] using (S.mem_symmetry g _ _ _).mp hx
  change S.atomic.MemF _ (child X a) X ∧ S.atomic.MemF _ (child X b) X ∧
    A.edge _ (child X a) (child X b)
  rw [ha, hb]
  exact ⟨hmem _ i.property.1, hmem _ i.property.2.1, A.move g hg i.property.2.2⟩

/-- A literal set of edges indexed in the name universe. -/
def family : EdgeFamily S where
  Index := Shrink.{u} (Entries A)
  left i := child X ((equivShrink.{u} (Entries A)).symm i).val.2.1
  right i := child X ((equivShrink.{u} (Entries A)).symm i).val.2.2
  cond i := ((equivShrink.{u} (Entries A)).symm i).val.1
  support := A.support
  small := A.small
  move g hg i := by
    obtain ⟨j, hj⟩ := A.entries_move g hg ((equivShrink.{u} (Entries A)).symm i)
    exact ⟨equivShrink.{u} (Entries A) j, by rw [Equiv.symm_apply_apply]; exact hj⟩

variable {p : P} {x y : S.Name}

theorem of_active (h : A.family.Active p x y) : A.edge p x y := by
  obtain ⟨i, hi, hx, hy⟩ := h
  let j := (equivShrink.{u} (Entries A)).symm i
  exact A.congr (S.atomic.eq_symm hx) (S.atomic.eq_symm hy) (A.mono hi j.property.2.2)

theorem of_neighbours (h : A.family.Neighbours p x y) : A.edge p x y ∨ A.edge p y x :=
  h.imp A.of_active A.of_active

private theorem active_at_children (a b : Edges X.raw)
    (hx : S.atomic.MemF p x X) (hy : S.atomic.MemF p y X)
    (ex : S.atomic.EqF p x (child X a)) (ey : S.atomic.EqF p y (child X b))
    (he : A.edge p x y) : A.family.Active p x y := by
  let i : Entries A := ⟨(p, a, b),
    (S.atomic.mem_congr ex (S.atomic.eq_refl p X)).mp hx,
    (S.atomic.mem_congr ey (S.atomic.eq_refl p X)).mp hy,
    A.congr ex ey he⟩
  refine ⟨equivShrink.{u} (Entries A) i, ?_⟩
  simp only [family, Equiv.symm_apply_apply]
  exact ⟨le_rfl, ex, ey⟩

/-- Both endpoints can be replaced at one condition. No common bound on
the ranks of the names on which the rule was originally defined is needed. -/
theorem active_below (hx : S.atomic.MemF p x X) (hy : S.atomic.MemF p y X)
    (he : A.edge p x y) : ∃ q, q ≤ p ∧ A.family.Active q x y := by
  obtain ⟨r, hrp, a, c, ha, _, ex⟩ := S.mem_iff.mp hx p le_rfl
  obtain ⟨q, hqr, b, d, hb, _, ey⟩ := S.mem_iff.mp hy r hrp
  have hqp := hqr.trans hrp
  exact ⟨q, hqp, A.active_at_children ⟨(a.raw, S.code c), ha⟩ ⟨(b.raw, S.code d), hb⟩
    (S.atomic.mem_mono hqp hx) (S.atomic.mem_mono hqp hy) (S.atomic.eq_mono hqr ex) ey
    (A.mono hqp he)⟩

theorem neighbours_below (hx : S.atomic.MemF p x X) (hy : S.atomic.MemF p y X)
    (he : A.edge p x y ∨ A.edge p y x) : ∃ q, q ≤ p ∧ A.family.Neighbours q x y := by
  rcases he with h | h
  · obtain ⟨q, hq, ha⟩ := A.active_below hx hy h
    exact ⟨q, hq, Or.inl ha⟩
  · obtain ⟨q, hq, ha⟩ := A.active_below hy hx h
    exact ⟨q, hq, Or.inr ha⟩

end
end NameEdges
end Halving.Forcing
