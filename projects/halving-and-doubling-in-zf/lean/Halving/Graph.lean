/- Paper reference: Halving-and-doubling.latex, §7.2, (8).
Asymmetry, uniqueness and dense coverage of the activated edges give the internal graph. -/

import Halving.Language

/-!
# Turning compatible local edges into one hereditarily symmetric graph

An edge is given by two names and a condition activating the edge. Conditions
can be incomparable, names may coincide locally, and neither endpoint need
be fixed individually by the support of the graph. All comparisons take
place at common extensions. See §7.2 of the paper.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Halving.Forcing

universe u v w
variable {P : Type w} [PartialOrder P] {Γ : Type v} [Group Γ]

/-- A set-sized list of names of edges and their activation conditions. -/
structure EdgeFamily (S : SymmetricSystem.{u} P Γ) where
  Index : Type u
  left : Index → S.Name
  right : Index → S.Name
  cond : Index → P
  support : Subgroup Γ
  small : support ∈ S.filter
  move : ∀ g ∈ support, ∀ i, ∃ j, left j = g • left i ∧ right j = g • right i ∧
    cond j = S.move g (cond i)

namespace EdgeFamily
variable {S : SymmetricSystem.{u} P Γ} (D : EdgeFamily S)

noncomputable section

section WithTop
variable [OrderTop P]

def pair (i : D.Index) : S.Name := (D.left i).opair (D.right i)

theorem stable (g : Γ) (hg : g ∈ D.support) (i : D.Index) (p : P) (h : p = D.cond i) :
    ∃ j, D.pair j = g • D.pair i ∧ S.move g p = D.cond j := by
  obtain ⟨j,hl,hr,hc⟩ := D.move g hg i
  exact ⟨j,by simp only [pair,hl,hr,SymmetricSystem.Name.smul_opair],h ▸ hc.symm⟩

/-- The actual name used for the ordered graph. -/
def graph : S.Name :=
  S.collect D.pair (fun i p => p = D.cond i) D.support D.small D.stable

theorem graph_fixed (g : Γ) (hg : g ∈ D.support) : g • D.graph = D.graph :=
  Subtype.ext (S.collectName_fixed D.pair (fun i p => p = D.cond i)
    D.support D.stable g hg)

end WithTop

def Active (p : P) (x y : S.Name) : Prop :=
  ∃ i, p ≤ D.cond i ∧ S.atomic.EqF p x (D.left i) ∧ S.atomic.EqF p y (D.right i)

def Neighbours (p : P) (x y : S.Name) : Prop := D.Active p x y ∨ D.Active p y x

theorem active_mono {q p : P} (h : q ≤ p) {x y : S.Name} (a : D.Active p x y) :
    D.Active q x y := by
  obtain ⟨i,hi,hx,hy⟩ := a
  exact ⟨i,h.trans hi,S.atomic.eq_mono h hx,S.atomic.eq_mono h hy⟩

theorem neighbours_mono {q p : P} (h : q ≤ p) {x y : S.Name} (a : D.Neighbours p x y) :
    D.Neighbours q x y := a.imp (D.active_mono h) (D.active_mono h)

section WithTop
variable [OrderTop P]

theorem app_graph (p : P) (x y : S.Name) :
    S.App p D.graph x y ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ D.Active r x y := by
  rw [S.app_iff_mem_opair,graph,S.mem_collect]
  constructor
  · intro h q hq
    obtain ⟨r,hr,i,a,ha,hra,e⟩ := h q hq
    exact ⟨r,hr,i,ha ▸ hra,S.eq_opair_iff.mp e⟩
  · intro h q hq
    obtain ⟨r,hr,i,hi,hx,hy⟩ := h q hq
    exact ⟨r,hr,i,D.cond i,rfl,hi,S.eq_opair_iff.mpr ⟨hx,hy⟩⟩

theorem active_app {p : P} {x y : S.Name} (a : D.Active p x y) : S.App p D.graph x y :=
  (D.app_graph p x y).mpr (fun q hq => ⟨q,le_rfl,D.active_mono hq a⟩)

theorem refine_joined {p : P} {x y : S.Name} (h : Joined S p D.graph x y) :
    ∃ q, q ≤ p ∧ D.Neighbours q x y := by
  rcases h with h | h
  · obtain ⟨q,hq,a⟩ := (D.app_graph _ _ _).mp h p le_rfl
    exact ⟨q,hq,Or.inl a⟩
  · obtain ⟨q,hq,a⟩ := (D.app_graph _ _ _).mp h p le_rfl
    exact ⟨q,hq,Or.inr a⟩

end WithTop

/-- These checks involve just the active entries at individual conditions.
No forcing assertion concerning the final graph occurs among them. -/
structure Coherent (p : P) (X : S.Name) : Prop where
  cover : ∀ x q, q ≤ p → S.atomic.MemF q x X →
    ∃ r, r ≤ q ∧ ∃ y, S.atomic.MemF r y X ∧ D.Neighbours r x y
  directed : ∀ q, q ≤ p → ∀ x y, D.Active q x y → ¬ D.Active q y x
  single : ∀ q, q ≤ p → ∀ x y z, D.Neighbours q x y → D.Neighbours q x z → S.atomic.EqF q y z

theorem forces_graph [OrderTop P] {p : P} {X : S.Name} (h : D.Coherent p X) :
    S.Forces ![X,D.graph] p matching := by
  apply forces_matching
  · intro x q hq hx
    obtain ⟨r,hr,y,hy,hxy⟩ := h.cover x q hq hx
    exact ⟨r,hr,y,hy,hxy.imp D.active_app D.active_app⟩
  · intro q hq x y hxy hyx
    obtain ⟨r,hr,a⟩ := (D.app_graph _ _ _).mp hxy q le_rfl
    obtain ⟨t,ht,b⟩ := (D.app_graph _ _ _).mp hyx r hr
    exact h.directed t (ht.trans (hr.trans hq)) x y (D.active_mono ht a) b
  · intro q hq x y z hxy hxz
    apply S.atomic_regular.1
    intro r hr
    obtain ⟨s,hs,a⟩ := D.refine_joined (p := r) (x := x) (y := y)
      (hxy.imp (S.app_mono hr) (S.app_mono hr))
    obtain ⟨t,ht,b⟩ := D.refine_joined (p := s) (x := x) (y := z)
      (hxz.imp (S.app_mono (hs.trans hr)) (S.app_mono (hs.trans hr)))
    exact ⟨t,ht.trans hs,h.single t (ht.trans (hs.trans (hr.trans hq))) x y z
      (D.neighbours_mono ht a) b⟩

end
end EdgeFamily

/-- A local list, possibly chosen after strengthening. The index type
may depend on the entire input name. -/
def HasLocalEdges (S : SymmetricSystem.{u} P Γ) (p : P) : Prop :=
  ∀ (X : S.Name) (q : P), q ≤ p → S.Forces ![X] q infiniteSet →
    ∃ r, r ≤ q ∧ ∃ D : EdgeFamily S, D.Coherent r X

theorem forces_halving [OrderTop P] {S : SymmetricSystem.{u} P Γ} {p : P}
    (h : HasLocalEdges S p) : S.Forces Fin.elim0 p universalHalving := by
  rw [SymmetricSystem.Forces, universalHalving, S.atomic.forceFormula_all S.atomic_regular]
  intro X
  have e : Fin.snoc (Fin.elim0 : Fin 0 → S.Name) X = ![X] := by
    funext i
    fin_cases i
    rfl
  rw [e,S.atomic.forceFormula_imp S.atomic_regular]
  intro q hq hx t ht
  obtain ⟨r,hr,D,hD⟩ := h X t (ht.trans hq) (S.atomic.forceFormula_mono ht hx)
  have e' : Fin.snoc ![X] D.graph = ![X,D.graph] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨r,hr,D.graph,by rw [e']; exact D.forces_graph hD⟩

end Halving.Forcing
