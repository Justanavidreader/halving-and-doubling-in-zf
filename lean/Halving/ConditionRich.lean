/- Paper reference: Halving-and-doubling.latex, §6.3 and §7.1.
Instead of evaluating all names together, obtain arbitrarily large packets
of distinct points below each condition. This suffices for the largest ideal. -/

import Halving.AssemblyEnlarge
import Halving.ConditionAssemblyRepresentatives
import Halving.ConditionEdges
import Halving.ConditionParity
import Halving.CodesRow

open OAI.PartitionConsistency.SetForcingNames
open Halving.Locality Halving.Locality.Geometry Halving.Support

namespace Halving.Locality.Geometry

universe u
variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {base s : D} {d : Data Val} {X : S.Name}

/-- Every stronger data condition can be extended to display arbitrarily
many distinct points on this *one* diagram. -/
def Rich (X : S.Name) (d : Data Val) (s : D) : Prop :=
  ∀ e ≤ d, ∀ n, ∃ u ≤ e, ∃ f : Fin n → S.Name,
    (∀ i, G.AtData X (nameRank X.raw) u s (f i)) ∧
    ∀ i j, ∀ c ≤ u, S.atomic.EqF (c,s) (f i) (f j) → i = j

/-- Enlarging a diagram preserves the number of certified distinct
points. Local decision is needed to reflect any new equality back. -/
theorem rich_mono (a : s ≤ base) (h : G.Rich X d base) : G.Rich X d s := by
  intro e he n
  obtain ⟨u,hu,f,hf,dist⟩ := h e he n
  refine ⟨u,hu,f,fun i => G.atData_incl a (hf i),?_⟩
  intro i j c hc eq
  have eq' := G.decision (G.stable_eq (hf i).1 (hf j).1) a eq
  exact dist i j c hc (S.atomic.eq_mono
    (show (c,base) ≤ G.trigger c base from ⟨le_cut _ _ _,le_rfl⟩) eq')

/-- Either enough elements can already be named at the base or we get
one stable member on a proper ideal on some stronger condition. -/
theorem rich_or_proper (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hc : G.InCone base) (chains : HasCofinalChains (Set.Iic base))
    (hi : S.Forces ![X] (d,base) infiniteSet) :
    G.Rich X d base ∨ ∃ e ≤ d, ∃ (J : Order.Ideal (Set.Iic base)),
      ⊤ ∉ J ∧ ∃ r : Set.Iic base, ∃ x, G.StableAt X (nameRank X.raw) J e r x := by
  by_cases desc : G.CanDescend d base X
  · left
    intro e he n
    obtain ⟨c,hc,h⟩ := G.room_below local_dense hX hi desc n ⟨e,he⟩
    exact ⟨c.val,hc,h⟩
  right
  unfold CanDescend at desc
  push Not at desc
  obtain ⟨c,hcd,s,hs,x,hx,hr,hm,no⟩ := desc
  let r : Set.Iic base := ⟨s,hs⟩
  have a : G.AtData X (nameRank X.raw) c r.val x := ⟨hx,hr,hm⟩
  obtain ⟨e,he,stable⟩ := G.stabilize_name hX hc chains a
  have ae := G.atData_mono he a
  obtain ⟨hne,hl,hdir⟩ := G.idealAt_properties hX hc (r := r) ae
  let J : Order.Ideal (Set.Iic base) := ⟨⟨G.idealAt X (nameRank X.raw) r x e,hl⟩,hne,hdir⟩
  refine ⟨e,he.trans hcd,J,?_,r,x,ae,stable⟩
  rintro ⟨v,_,hv,y,hy,hxy⟩
  have vb : v.val = base := le_antisymm v.property hv
  exact no e he y (vb ▸ hy.1) hy.2.1 (S.atomic.eq_symm hxy)

end Halving.Locality.Geometry

namespace Halving.Codes.Row
open Halving.ConditionCodes
noncomputable section

universe u
variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  (a : Row F R m)

theorem root_live (top : a.J = Set.univ) (low : ∀ k : a.K, k = 0)
    {p : SumData h t B} {x} (hx : F.AtData a.input a.rank p base x) :
    a.Live Set.univ p x := by
  have whole (q) (hq : q ≤ p) : F.idealAt a.input a.rank a.scope x q = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun s => ⟨⊤,le_top,le_top,x,F.atData_mono hq hx,
      (system (Motion.sumProductAction B d)).atomic.eq_refl _ _⟩
  refine (a.live_iff _).mpr ⟨F.atData_incl a.scope.property hx,(whole _ le_rfl).trans top.symm,
    fun q hq => (whole q hq).trans (whole p le_rfl).symm,?_⟩
  intro q hq k
  rw [low k,zero_vadd]
  exact iff_of_true ((system (Motion.sumProductAction B d)).atomic.eq_refl _ _) trivial

/-- At the largest ideal every rotation is trivial. The arbitrarily
large finite packets above exclude every nonempty finite exact set. -/
theorem good_at_root (b : Cut ↪ B)
    (r : Code h m (system (Motion.sumProductAction B d)).Name →
      Code h m (system (Motion.sumProductAction B d)).Name → Prop) [IsWellOrder _ r]
    (top : a.J = Set.univ) (low : ∀ k : a.K, k = 0)
    (rank : a.rank = nameRank a.input.raw)
    {d₀ p : SumData h t B} (rich : F.Rich a.input d₀ base) (hp : p ≤ d₀) (H : Set a.K) :
    (a.codes b H).Good r p := by
  intro q hq Z hZ allZ
  rcases Z.eq_empty_or_nonempty with hz|⟨c,hc⟩
  · simp [hz]
  obtain ⟨x,hx,_⟩ := hZ c hc
  have stab := ((a.live_iff H).mp hx).2.2.2
  have eqH : H = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    apply (stab q le_rfl k).mp
    rw [low k,zero_vadd]
    exact (system (Motion.sumProductAction B d)).atomic.eq_refl _ _
  have E : (a.codes b H).ExactOccupancy r q Z := ⟨hZ,fun {s i} hs hi => allZ s hs i hi⟩
  exfalso
  apply (Nat.not_succ_le_self Z.card)
  apply E.card_ge_of_copies
  obtain ⟨v,hv,f,hf,hd⟩ := rich q (hq.trans hp) (Z.card + 1)
  refine ⟨v,hv,f,?_,?_⟩
  · intro i
    change a.Live H v (f i)
    rw [eqH]
    exact a.root_live top low (rank.symm ▸ hf i)
  · intro s hs i j hij k he
    rw [low k,zero_vadd] at he
    have eq := a.eq_plain he
    have ref := F.decision (F.stable_eq (hf i).1 (hf j).1) a.scope.property eq
    exact hij (hd i j s hs ((system (Motion.sumProductAction B d)).atomic.eq_mono
      (show (s,base) ≤ F.trigger s base from ⟨le_cut _ _ _,le_rfl⟩) ref))

end
end Halving.Codes.Row
