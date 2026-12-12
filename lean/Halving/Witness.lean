/- Paper reference: Halving-and-doubling.latex, §4.
Finitely many forced edge decisions suffice to obstruct two disjoint self-embeddings. -/

import Halving.WitnessBasic
import Halving.Infinity

/-!
# Non-doubling in symmetric forcing

The argument only decides finitely many edge values below a common
condition. It never selects an entire external function on the cycles.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Halving.Cycles

namespace Halving.Forcing

universe u v w t
variable {P : Type w} [PartialOrder P] {Γ : Type v} [Group Γ]
variable {S : SymmetricSystem.{u} P Γ} {I : Type t} {h : I → ℕ}

private theorem decideFinite {A B : Type*} [Fintype A] [Nonempty B] {p : P}
    (R : P → A → B → Prop)
    (mono : ∀ {q r x y}, r ≤ q → R q x y → R r x y)
    (total : ∀ x q, q ≤ p → ∃ r, r ≤ q ∧ ∃ y, R r x y) :
    ∃ q, q ≤ p ∧ ∃ g : A → B, ∀ x, R q x (g x) := by
  classical
  suffices ∀ s : Finset A, ∃ q, q ≤ p ∧ ∃ g : A → B, ∀ x ∈ s, R q x (g x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => Classical.arbitrary B,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q,hq,g,hg⟩ := ih
    obtain ⟨r,hr,b,hb⟩ := total a q hq
    refine ⟨r,hr.trans hq,Function.update g a b,?_⟩
    intro x hx
    by_cases he : x = a
    · subst x; simpa using hb
    · rw [Function.update_of_ne he]
      exact mono hr (hg _ ((Finset.mem_insert.mp hx).resolve_left he))

/-- What the two internal injections imply about individual forced edges. -/
structure EmbeddingsAt (S : SymmetricSystem.{u} P Γ)
    (X : S.Name) (f : Bool → S.Name) (p : P) : Prop where
  total : ∀ b x q, q ≤ p → S.atomic.MemF q x X →
    ∃ r, r ≤ q ∧ ∃ y, S.atomic.MemF r y X ∧ S.App r (f b) x y
  cancel : ∀ q, q ≤ p → ∀ b c x y z, S.atomic.MemF q x X → S.atomic.MemF q y X →
    S.App q (f b) x z → S.App q (f c) y z → b = c ∧ S.atomic.EqF q x y

theorem embeddings_of_forces {p : P} {X f g : S.Name}
    (hfg : S.Forces ![X,f,g] p twoCopies) :
    EmbeddingsAt S X (fun b => if b then g else f) p := by
  simp only [SymmetricSystem.Forces, twoCopies, SetLanguage.injection,
    SetLanguage.mapsTo, S.atomic.forceFormula_rename S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, S.atomic.forceFormula_all S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_equal,
    ForcingQuotient.AtomicData.forceFormula_mem, ForcingQuotient.AtomicData.forceFormula_bot,
    S.forces_edge] at hfg
  constructor
  · intro b x q hqp hx
    cases b
    · obtain ⟨r,hr,y,hy,_⟩ := S.functionOn_total _ _ _ _ hfg.1.1.1 x hqp hx q le_rfl
      exact ⟨r,hr,y,hfg.1.1.2 x y r (hr.trans hqp) (S.atomic.mem_mono hr hx) r le_rfl hy,hy⟩
    · obtain ⟨r,hr,y,hy,_⟩ := S.functionOn_total _ _ _ _ hfg.2.1.1.1 x hqp hx q le_rfl
      exact ⟨r,hr,y,hfg.2.1.1.2 x y r (hr.trans hqp) (S.atomic.mem_mono hr hx) r le_rfl hy,hy⟩
  · intro q hq b c x y z hx hy ex ey
    cases b <;> cases c
    · exact ⟨rfl,hfg.1.2 x y z q hq hx q le_rfl hy q le_rfl ⟨ex,ey⟩⟩
    · exact (hfg.2.2 x y z q hq ⟨hx,hy⟩ q le_rfl ⟨ex,ey⟩).elim
    · exact (hfg.2.2 y x z q hq ⟨hy,hx⟩ q le_rfl ⟨ey,ex⟩).elim
    · exact ⟨rfl,hfg.2.1.2 x y z q hq hx q le_rfl hy q le_rfl ⟨ex,ey⟩⟩

namespace CycleNames
variable (N : CycleNames S h)

theorem no_embeddings {p a : P} (test : N.RotationTest p)
    (ha : a ≤ p) (f : Bool → S.Name) : ¬ EmbeddingsAt S N.carrier f a := by
  intro emb
  obtain ⟨q,hq,i,n,hi,replace⟩ := test f a ha
  let R : P → Bool × C (h i) → C (h i) → Prop :=
    fun r e k => S.App r (f e.1) (N.point ⟨i,e.2⟩) (N.point ⟨i,k⟩)
  have hit (b : Bool) (k : C (h i)) (r : P) (hr : r ≤ q) :
      ∃ s, s ≤ r ∧ ∃ j, R s (b,k) j := by
    obtain ⟨s,hs,y,hy,he⟩ := emb.total b _ r (hr.trans hq) (N.mem _ ⟨i,k⟩)
    obtain ⟨u,hu,z,hz⟩ := N.exhaustive s y hy
    have e := (S.app_congr (S.atomic.eq_refl u _) (S.atomic.eq_refl u _) hz).mp
      (S.app_mono hu he)
    have hzi : z.1 = i := by
      by_contra hne
      obtain ⟨c,g,hc,hxy,hfg,hg,t,ht,ht'⟩ :=
        replace b k z hne u (hu.trans (hs.trans hr)) e
      have moved := (S.app_symmetry g c _ _ _).mp hxy
      rw [hfg,hg,hg,rotate_step_fixed hne] at moved
      have conflict := emb.cancel t (ht.trans (hc.trans hq)) b b _ _ _
        (N.mem _ _) (N.mem _ _) (S.app_mono ht' moved) (S.app_mono ht hxy)
      exact rotate_step_ne hi k (N.distinct t _ _ conflict.2)
    exact ⟨u,hu.trans hs,coord z hzi,by simpa [R] using e⟩
  obtain ⟨s,hs,g,hg⟩ := decideFinite (p := q) R (fun h a => S.app_mono h a)
    (fun x r hr => hit x.1 x.2 r hr)
  have inj : Function.Injective g := by
    intro x y e
    have h1 := hg x
    rw [e] at h1
    have eq := emb.cancel s (hs.trans hq) x.1 y.1 _ _ _ (N.mem _ _) (N.mem _ _) h1 (hg y)
    exact Prod.ext eq.1 (eq_of_heq (Sigma.mk.inj (N.distinct s _ _ eq.2)).2)
  have hcard := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,Fintype.card_bool,card_cycle] at hcard
  have hpos : 0 < 2 ^ h i := Nat.pow_pos (by decide)
  omega

theorem forces_infinite (unbounded : ∀ n, ∃ i, n < h i) (p : P) :
    S.Forces ![N.carrier] p infiniteSet := by
  let _ := infinite_point unbounded
  let e : ℕ ↪ Point h := Infinite.natEmbedding _
  exact forces_infiniteSet_of_seq S (fun n => N.point (e n)) (fun n => N.mem p (e n))
    (fun q _ i j he => e.injective (N.distinct q _ _ he))

theorem forces_not_doubling {p : P} (test : N.RotationTest p)
    (unbounded : ∀ n, ∃ i, n < h i) :
    S.Forces Fin.elim0 p universalDoubling.neg := by
  rw [SymmetricSystem.Forces, S.atomic.forceFormula_neg S.atomic_regular]
  intro a ha hd
  rw [universalDoubling,S.atomic.forceFormula_all S.atomic_regular] at hd
  have hX := hd N.carrier
  have e : Fin.snoc (Fin.elim0 : Fin 0 → S.Name) N.carrier = ![N.carrier] := by
    funext i; fin_cases i; rfl
  rw [e,S.atomic.forceFormula_imp S.atomic_regular] at hX
  obtain ⟨r,hr,f,hf⟩ := hX a le_rfl (N.forces_infinite unbounded a) a le_rfl
  obtain ⟨s,hs,g,hg⟩ := hf r le_rfl
  have eq : Fin.snoc (Fin.snoc ![N.carrier] f) g = ![N.carrier,f,g] := by
    funext i; fin_cases i <;> rfl
  rw [eq] at hg
  exact N.no_embeddings test (hs.trans (hr.trans ha)) _ (embeddings_of_forces hg)

end CycleNames
end Halving.Forcing
