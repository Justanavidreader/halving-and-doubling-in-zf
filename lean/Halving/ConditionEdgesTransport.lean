/- Paper reference: Halving-and-doubling.latex, §7.1.
Two related systems of live names give the same oriented edges under transport. -/

import Halving.ConditionEdges
import Halving.RowLink

/-!
# Transport of selected pairings

Halving-and-doubling.latex, §7.1. The same well-orders are used at
different presentations. The link only has to transport individual
records, forced equality and the action. The choice of a partner and
the chosen direction then transport automatically.
-/

namespace Halving.ConditionCodes.Link

open BooleanPairing
universe u v w u' v' w' c
variable {P : Type u} {K : Type v} {X : Type w}
  {P' : Type u'} {K' : Type v'} {X' : Type w'} {C : Type c}
  [PartialOrder P] [AddCommGroup K] [AddAction K X]
  [PartialOrder P'] [AddCommGroup K'] [AddAction K' X']
  {A : ConditionCodes P K X C} {A' : ConditionCodes P' K' X' C} {e : P ≃o P'}
  (L : Link A A' e) (r : C → C → Prop) (s : C × C → C × C → Prop)
  [IsWellOrder (C × C) s] {p : P} {x y : X} {x' y' : X'} {a b z : C}

include L in
theorem good_iff : A.Good r p ↔ A'.Good r (e p) := by
  constructor
  · intro h q hq F hF bound
    obtain ⟨t,rfl⟩ := e.surjective q
    exact h t (e.le_iff_le.mp hq) F (fun c hc => (L.occ_iff r).mpr (hF c hc))
      (fun w hw c hc => bound (e w) (e.monotone hw) c ((L.occ_iff r).mp hc))
  · intro h q hq F hF bound
    apply h (e q) (e.monotone hq) F (fun c hc => (L.occ_iff r).mp (hF c hc))
    intro w hw c hc
    obtain ⟨t,rfl⟩ := e.surjective w
    exact bound t (e.le_iff_le.mp hw) c ((L.occ_iff r).mpr hc)

theorem pair_iff (hx : L.rel p x x') (hy : L.rel p y y') :
    A.pairAt r p x y a b z ↔ A'.pairAt r (e p) x' y' a b z := by
  simp only [pairAt,(L.lives hx).1,(L.lives hy).1,(L.lives hx).2,(L.lives hy).2,
    true_and,L.code_iff r hx,L.code_iff r hy,L.first_iff r hx hy]

include L in
theorem minimal_iff : A.minimal r p a b z ↔ A'.minimal r (e p) a b z := by
  constructor
  · intro h q hq u v w hw
    obtain ⟨t,rfl⟩ := e.surjective q
    obtain ⟨i,hi⟩ := L.back hw.1
    obtain ⟨j,hj⟩ := L.back hw.2.1
    exact h t (e.le_iff_le.mp hq) i j w ((L.pair_iff r hi hj).mpr hw)
  · intro h q hq u v w hw
    obtain ⟨i,hi⟩ := L.forth hw.1
    obtain ⟨j,hj⟩ := L.forth hw.2.1
    exact h (e q) (e.monotone hq) i j w ((L.pair_iff r hi hj).mp hw)

theorem edge_iff (hx : L.rel p x x') (hy : L.rel p y y') :
    A.edge r s p x y ↔ A'.edge r s (e p) x' y' := by
  have eq : ∀ p c, A.eligible r p c ↔ A'.eligible r (e p) c :=
    fun _ _ => and_congr (L.good_iff r) (L.occ_iff r)
  simp only [edge,L.pair_iff r hx hy,rel_transport s _ e eq,L.minimal_iff r]

end Halving.ConditionCodes.Link
