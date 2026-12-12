/- Paper reference: Halving-and-doubling.latex, §§6 and 7.1.
The stabilizer classes partition the stable points in a chart, and each class has its own pairing. -/

import Halving.ConditionAssemblyCharts
import Halving.ConditionEdges
import Halving.ConditionStabilizer
import Halving.CodesRow

/-!
# One chart from the condition codes of its stabilizer classes

Take the union of the oriented tests over all stabilizers at one scope.
Equal live names have the same stabilizer, so two tests touching at an
endpoint are compared in a single class. The countable decision lemma
makes a class visible densely among stable names.
-/

open OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.Forcing

namespace Halving.Codes.Row

noncomputable section

universe u

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ} [PartialOrder D] [Group G]
  {L : Set I} {m : ℕ} {base : D} {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  (a : Row F R m)

local notation "Nm" => SymmetricSystem.Name (system (Motion.sumProductAction B d))

variable {p : SumData h t B} {x y : (system (Motion.sumProductAction B d)).Name} {H H' : Set a.K}

theorem live_stable (hx : a.Live H p x) : F.StableAt a.input a.rank a.J p a.scope x := by
  obtain ⟨ha, he, hs, _⟩ := (a.live_iff H).mp hx
  exact ⟨ha, fun q hq => (hs q hq).trans he⟩

theorem live_eq_iff (hx : a.Live H p x) (hy : a.Live H' p y) :
    a.Equal p x y ↔ (system (Motion.sumProductAction B d)).atomic.EqF (p, a.scope.val) x y := by
  obtain ⟨_, hx'⟩ := (hx p le_rfl).1
  obtain ⟨_, hy'⟩ := (hy p le_rfl).1
  exact a.eq_iff hx'.adm hy'.adm

theorem stable_live_dense (hx : F.StableAt a.input a.rank a.J p a.scope x) :
    ∃ q ≤ p, ∃ H : Set a.K, a.Live H q x := by
  obtain ⟨q, hqp, dec⟩ := decide_rotation_stabilizer x a.scope.val p
  let H : Set a.K := {k | (system (Motion.sumProductAction B d)).atomic.EqF (q, a.scope.val) (k +ᵥ x) x}
  have hs := hx.mono_data hqp
  refine ⟨q, hqp, H, (a.live_iff H).mpr ⟨hs.1, hs.ideal_eq, ?_, ?_⟩⟩
  · exact fun e he => (hs.2 e he).trans hs.ideal_eq.symm
  · intro e he k
    exact rotation_decisions_persist x a.scope.val he dec k.val

theorem live_class_eq (b : Cut ↪ B) (hx : a.Live H p x) (hy : a.Live H' p y)
    (he : (system (Motion.sumProductAction B d)).atomic.EqF (p, a.scope.val) x y) : H = H' := by
  have ex := (a.live_eq_iff hx hy).mpr he
  have eqv := (a.codes b H).equiv p
  ext k
  rw [← (hx p le_rfl).2 k, ← (hy p le_rfl).2 k]
  have ek := a.eq_vadd ex k
  exact ⟨fun h => eqv.trans (eqv.symm ek) (eqv.trans h ex),
    fun h => eqv.trans ek (eqv.trans h (eqv.symm ex))⟩

variable (b : Cut ↪ B)
  (r : Code h m (system (Motion.sumProductAction B d)).Name →
    Code h m (system (Motion.sumProductAction B d)).Name → Prop)
  (s : (Code h m (system (Motion.sumProductAction B d)).Name ×
    Code h m (system (Motion.sumProductAction B d)).Name) →
    (Code h m (system (Motion.sumProductAction B d)).Name ×
      Code h m (system (Motion.sumProductAction B d)).Name) → Prop)
  [IsWellOrder _ s]

/-- The class of an endpoint is an exact, persistent stabilizer. -/
def ChartEdge (p : SumData h t B) (x y : Nm) : Prop :=
  ∃ H : Set a.K, (a.codes b H).edge r s p x y

private theorem chart_neighbour (h : a.ChartEdge b r s p x y ∨ a.ChartEdge b r s p y x) :
    ∃ H : Set a.K, (a.codes b H).edge r s p x y ∨ (a.codes b H).edge r s p y x := by
  rcases h with ⟨H, h⟩ | ⟨H, h⟩
  · exact ⟨H, Or.inl h⟩
  · exact ⟨H, Or.inr h⟩

variable [IsWellOrder _ r]
  (J : Order.Ideal (Set.Iic base)) (hJ : a.J = (J : Set (Set.Iic base)))
  (hscope : a.scope ∈ J) (hrank : a.rank = nameRank a.input.raw)

/-- Matching within each exact class gives the comparisons for the
entire chart. All equality checks are at the current data condition. -/
def conditionChart : ConditionChart F base a.input J where
  scope := a.scope
  scope_mem := hscope
  edge := a.ChartEdge b r s
  mono := by
    rintro _ _ _ _ h ⟨H, he⟩
    exact ⟨H, (a.codes b H).edge_mono r s h he⟩
  endpoints := by
    rintro p x y ⟨H, he⟩
    obtain ⟨hx, hy⟩ := (a.codes b H).edge_live r s he
    rw [← hJ, ← hrank]
    exact ⟨a.live_stable hx, a.live_stable hy⟩
  asymm := by
    rintro p x y u v ⟨H, hxy⟩ ⟨H', huv⟩ hxv hyu
    obtain ⟨hx, hy⟩ := (a.codes b H).edge_live r s hxy
    obtain ⟨hu, hv⟩ := (a.codes b H').edge_live r s huv
    have e := a.live_class_eq b hx hv hxv
    subst H'
    exact (a.codes b H).edge_asymm r s hxy huv ((a.live_eq_iff hx hv).mpr hxv)
      ((a.live_eq_iff hy hu).mpr hyu)
  single := by
    intro p x y u v hxy huv hxu
    obtain ⟨H, hxy⟩ := a.chart_neighbour b r s hxy
    obtain ⟨H', huv⟩ := a.chart_neighbour b r s huv
    have live {H : Set a.K} {u v : Nm}
        (h : (a.codes b H).edge r s p u v ∨ (a.codes b H).edge r s p v u) :
        a.Live H p u ∧ a.Live H p v :=
      h.elim ((a.codes b H).edge_live r s) (fun h => ((a.codes b H).edge_live r s h).symm)
    obtain ⟨hx, hy⟩ := live hxy
    obtain ⟨hu, hv⟩ := live huv
    have he := a.live_class_eq b hx hu hxu
    subst H'
    exact (a.live_eq_iff hy hv).mp
      ((a.codes b H).edge_unique r s hxy huv ((a.live_eq_iff hx hu).mpr hxu))

/-- Dense coverage needs finite parity only below the starting data
condition and only for a live class. -/
theorem conditionChart_covers {p₀ : SumData h t B}
    (good : ∀ q ≤ p₀, ∀ (x : Nm) (H : Set a.K), a.Live H q x → (a.codes b H).Good r q) :
    (a.conditionChart b r s J hJ hscope hrank).Covers p₀ := by
  intro p x hp hx
  change F.StableAt a.input (nameRank a.input.raw) J p a.scope x at hx
  rw [← hJ, ← hrank] at hx
  obtain ⟨q, hqp, H, hq⟩ := a.stable_live_dense hx
  have closed : BooleanPairing.CountablyClosed (SumData h t B) :=
    fun f hf => PartialAssignment.countably_closed f (antitone_nat_of_succ_le hf)
  obtain ⟨e, he, y, h⟩ := (a.codes b H).edge_dense r s (good q (hqp.trans hp) x H hq) closed hq
  exact ⟨e, he.trans hqp, y, h.imp (fun h => ⟨H, h⟩) (fun h => ⟨H, h⟩)⟩

end

end Halving.Codes.Row
