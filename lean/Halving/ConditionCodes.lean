import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Order.WellFounded

/-!
# Deciding individual codes below a condition

Halving-and-doubling.latex, Lemma 7 and §7.1. Instead of evaluating an
entire table at a generic, decide the least possible code of a *particular*
pair on a dense set. For a given ideal and stabilizer class, the points are
names. Equality means equality forced at the indicated condition.
-/

namespace Halving

universe u v w a
variable {P : Type u} {K : Type v} {X : Type w} {C : Type a}
  [PartialOrder P] [AddCommGroup K] [AddAction K X]

/-- One stabilizer class on a single ideal. Only the last field uses
the equality of stabilizers, and it does so on every refinement. -/
structure ConditionCodes (P : Type u) (K : Type v) (X : Type w) (C : Type a)
    [PartialOrder P] [AddCommGroup K] [AddAction K X] where
  eq : P → X → X → Prop
  live : P → X → Prop
  raw : P → X → X → C → Prop
  equiv : ∀ p, Equivalence (eq p)
  eq_mono : ∀ {p q x y}, q ≤ p → eq p x y → eq q x y
  eq_vadd : ∀ {p x y}, eq p x y → ∀ k : K, eq p (k +ᵥ x) (k +ᵥ y)
  live_mono : ∀ {p q x}, q ≤ p → live p x → live q x
  live_vadd : ∀ {p x}, live p x → ∀ k : K, live p (k +ᵥ x)
  raw_mono : ∀ {p q x y c}, q ≤ p → raw p x y c → raw q x y c
  raw_dense : ∀ {p x y}, live p x → live p y → ∃ q ≤ p, ∃ c, raw q x y c
  raw_unique : ∀ {p x y x' y' c}, raw p x y c → raw p x' y' c →
    ∃ k : K, eq p (k +ᵥ x) x' ∧ eq p (k +ᵥ y) y'
  same_stabilizer : ∀ {p x y}, live p x → live p y →
    ∀ k : K, eq p (k +ᵥ x) x → eq p (k +ᵥ y) y

namespace ConditionCodes

variable (A : ConditionCodes P K X C) {p q : P} {x y z x' y' : X} {c c' : C}

/-- Saturate under equality and a single simultaneous rotation. -/
def describes (p : P) (x y : X) (c : C) : Prop :=
  ∃ x' y', A.raw p x' y' c ∧ ∃ k : K, A.eq p (k +ᵥ x) x' ∧ A.eq p (k +ᵥ y) y'

/-- Least among all possibilities at this condition or any refinement. -/
def first (r : C → C → Prop) (p : P) (x y : X) (c : C) : Prop :=
  A.describes p x y c ∧ ∀ q, q ≤ p → ∀ b, A.describes q x y b → ¬ r b c

def code (r : C → C → Prop) (p : P) (x : X) (c : C) : Prop := A.first r p x x c

def occ (r : C → C → Prop) (p : P) (c : C) : Prop :=
  ∃ x, A.live p x ∧ A.code r p x c


theorem describes_mono {b : C} (le : q ≤ p) (d : A.describes p x y b) :
    A.describes q x y b := by
  obtain ⟨u,v,h,k,hx,hy⟩ := d
  exact ⟨u,v,A.raw_mono le h,k,A.eq_mono le hx,A.eq_mono le hy⟩

theorem describes_shift {b : C} {k : K}
    (hx : A.eq p (k +ᵥ x) x') (hy : A.eq p (k +ᵥ y) y')
    (d : A.describes p x' y' b) : A.describes p x y b := by
  obtain ⟨u,v,h,l,hu,hv⟩ := d
  refine ⟨u,v,h,l+k,?_,?_⟩
  · rw [add_vadd]; exact (A.equiv p).trans (A.eq_vadd hx l) hu
  · rw [add_vadd]; exact (A.equiv p).trans (A.eq_vadd hy l) hv

theorem describes_unique {b : C} (a : A.describes p x y b) (d : A.describes p x' y' b) :
    ∃ k : K, A.eq p (k +ᵥ x) x' ∧ A.eq p (k +ᵥ y) y' := by
  obtain ⟨u,v,e,i,hu,hv⟩ := a
  obtain ⟨u',v',e',j,hu',hv'⟩ := d
  obtain ⟨k,hk,hl⟩ := A.raw_unique e e'
  have combine {z z' a b : X} (h : A.eq p (i +ᵥ z) a) (h' : A.eq p (j +ᵥ z') b)
      (h'' : A.eq p (k +ᵥ a) b) : A.eq p ((-j + (k + i)) +ᵥ z) z' := by
    have h₀ := (A.equiv p).trans ((A.equiv p).trans (A.eq_vadd h k) h'') ((A.equiv p).symm h')
    simpa only [add_vadd, neg_vadd_vadd] using A.eq_vadd h₀ (-j)
  exact ⟨_,combine hu hu' hk,combine hv hv' hl⟩

theorem undo {k : K} (hx : A.eq p (k +ᵥ x) x') : A.eq p ((-k) +ᵥ x') x := by
  simpa only [neg_vadd_vadd] using A.eq_vadd ((A.equiv p).symm hx) (-k)

variable (r : C → C → Prop)

theorem first_mono (le : q ≤ p) (a : A.first r p x y c) : A.first r q x y c :=
  ⟨A.describes_mono le a.1,fun s hs => a.2 s (hs.trans le)⟩

theorem code_mono (le : q ≤ p) (a : A.code r p x c) : A.code r q x c :=
  A.first_mono r le a

theorem occ_mono (le : q ≤ p) (a : A.occ r p c) : A.occ r q c := by
  obtain ⟨u,hu,he⟩ := a
  exact ⟨u,A.live_mono le hu,A.code_mono r le he⟩

theorem first_shift {k : K} (hx : A.eq p (k +ᵥ x) x') (hy : A.eq p (k +ᵥ y) y')
    (d : A.first r p x' y' c) : A.first r p x y c := by
  refine ⟨A.describes_shift hx hy d.1,?_⟩
  intro q hq b e
  exact d.2 q hq b (A.describes_shift (A.eq_mono hq (A.undo hx)) (A.eq_mono hq (A.undo hy)) e)

variable [IsWellOrder C r]

theorem first_dense (hx : A.live p x) (hy : A.live p y) :
    ∃ q ≤ p, ∃ c, A.first r q x y c := by
  let T := {c | ∃ q ≤ p, A.describes q x y c}
  have ht : T.Nonempty := by
    obtain ⟨q,hq,b,h⟩ := A.raw_dense hx hy
    refine ⟨b,q,hq,x,y,h,0,?_,?_⟩ <;> rw [zero_vadd] <;> exact (A.equiv q).refl _
  have wf : WellFounded r := IsWellOrder.wf
  obtain ⟨q,hq,a⟩ := wf.min_mem T ht
  exact ⟨q,hq,_,a,fun s hs b hb => wf.not_lt_min T ⟨s,hs.trans hq,hb⟩⟩

theorem code_dense (hx : A.live p x) :
    ∃ q ≤ p, ∃ c, A.code r q x c := A.first_dense r hx hx

theorem first_iff (a : A.first r p x y c) (b : A.first r p x' y' c') :
    c = c' ↔ ∃ k : K, A.eq p (k +ᵥ x) x' ∧ A.eq p (k +ᵥ y) y' := by
  constructor
  · rintro rfl
    exact A.describes_unique a.1 b.1
  · rintro ⟨k,hx,hy⟩
    have d := A.first_shift r hx hy b
    rcases trichotomous_of r c c' with h|h|h
    · exact (d.2 p le_rfl c a.1 h).elim
    · exact h
    · exact (a.2 p le_rfl c' d.1 h).elim

theorem code_iff (hx : A.code r p x c) (hy : A.code r p y c') :
    c = c' ↔ ∃ k : K, A.eq p (k +ᵥ x) y := by
  simpa only [and_self] using A.first_iff r hx hy

end ConditionCodes
end Halving
