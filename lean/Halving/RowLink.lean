/- Paper reference: Halving-and-doubling.latex, §7.1.
Point codes and diagonal codes agree on corresponding live representatives. -/

import Halving.ConditionCodes

namespace Halving.ConditionCodes

universe u v w u' v' w' c

variable {P : Type u} {K : Type v} {X : Type w}
  {P' : Type u'} {K' : Type v'} {X' : Type w'} {C : Type c}
  [PartialOrder P] [AddCommGroup K] [AddAction K X]
  [PartialOrder P'] [AddCommGroup K'] [AddAction K' X']

/-- Correspondence of live representatives over isomorphic condition posets.
The descriptions use raw certificates saturated under equality and a common rotation. -/
structure Link (A : ConditionCodes P K X C) (A' : ConditionCodes P' K' X' C)
    (e : P ≃o P') where
  rotation : K ≃+ K'
  rel : P → X → X' → Prop
  mono : ∀ {p q x x'}, q ≤ p → rel p x x' → rel q x x'
  lives : ∀ {p x x'}, rel p x x' → A.live p x ∧ A'.live (e p) x'
  forth : ∀ {p x}, A.live p x → ∃ x', rel p x x'
  back : ∀ {p x'}, A'.live (e p) x' → ∃ x, rel p x x'
  shift_iff : ∀ {p x y x' y'}, rel p x x' → rel p y y' → ∀ k : K,
    A.eq p (k +ᵥ x) y ↔ A'.eq (e p) (rotation k +ᵥ x') y'
  describes_iff : ∀ {p x y x' y' c}, rel p x x' → rel p y y' →
    (A.describes p x y c ↔ A'.describes (e p) x' y' c)

namespace Link

variable {A : ConditionCodes P K X C} {A' : ConditionCodes P' K' X' C} {e : P ≃o P'}
variable (L : Link A A' e) {p : P} {x y : X} {x' y' : X'} {z : C}

theorem eq_iff (hx : L.rel p x x') (hy : L.rel p y y') :
    A.eq p x y ↔ A'.eq (e p) x' y' := by
  simpa only [map_zero, zero_vadd] using L.shift_iff hx hy 0

theorem first_iff (r : C → C → Prop) (hx : L.rel p x x') (hy : L.rel p y y') :
    A.first r p x y z ↔ A'.first r (e p) x' y' z := by
  constructor
  · intro hf
    refine ⟨(L.describes_iff hx hy).mp hf.1, ?_⟩
    intro q hq b hb
    obtain ⟨s, rfl⟩ := e.surjective q
    have hs := e.le_iff_le.mp hq
    exact hf.2 s hs b ((L.describes_iff (L.mono hs hx) (L.mono hs hy)).mpr hb)
  · intro hf
    refine ⟨(L.describes_iff hx hy).mpr hf.1, ?_⟩
    intro s hs b hb
    exact hf.2 (e s) (e.monotone hs) b ((L.describes_iff (L.mono hs hx) (L.mono hs hy)).mp hb)

theorem code_iff (r : C → C → Prop) (hx : L.rel p x x') :
    A.code r p x z ↔ A'.code r (e p) x' z :=
  L.first_iff r hx hx

include L in
theorem occ_iff (r : C → C → Prop) :
    A.occ r p z ↔ A'.occ r (e p) z := by
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨x', h⟩ := L.forth hx
    exact ⟨x', (L.lives h).2, (L.code_iff r h).mp hc⟩
  · rintro ⟨x', hx', hc⟩
    obtain ⟨x, h⟩ := L.back hx'
    exact ⟨x, (L.lives h).1, (L.code_iff r h).mpr hc⟩

end Link
end Halving.ConditionCodes
