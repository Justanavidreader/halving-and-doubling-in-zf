/- Paper reference: Halving-and-doubling.latex, §§6–7, (5)–(7).
At a fixed ideal and stabilizer the condition codes are realized on actual names. -/

import Halving.CodesRaw
import Halving.ConditionCodes
import Halving.AssemblyRepresentatives

/-!
# Condition codes on a specified ideal and stabilizer class

Only principal filters occur. The equality test includes all simultaneous
rotates, to give an equivariant relation even on nonlocal names. On
admissible names it is equivalent to ordinary forced equality.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes

noncomputable section
universe u

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}


/-- Parameters at a fixed scope in one ideal. -/
structure Row (F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)) (R : Layout h t L G (Set.Iic base))
    (m : ℕ) where
  input : (system (Motion.sumProductAction B d)).Name
  rank : Ordinal.{u}
  local_input : F.Local base input
  cone : F.InCone base
  ref : Reference R m
  J : Set (Set.Iic base)
  place : R.Place ref.ideal J
  scope : Set.Iic base
  low : R.low m scope
  facts : ∀ p : SumData h t B, LocalFacts R (Motion.sumProductAction B d) m
    (F.localNames (principal p) rank local_input cone)

namespace Row

variable {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)} {R : Layout h t L G (Set.Iic base)}
variable (a : Row F R m)

abbrev K := rotationGroup h (R.core a.J) m

abbrev names (p : SumData h t B) := F.localNames (principal p) a.rank a.local_input a.cone

def Equal (p : SumData h t B) (x y : (system (Motion.sumProductAction B d)).Name) : Prop :=
  ∀ k : a.K, (a.names p).eq a.scope (k +ᵥ x) (k +ᵥ y)

def Live (H : Set (a.K)) (p : SumData h t B) (x : (system (Motion.sumProductAction B d)).Name) : Prop :=
  ∀ q ≤ p, (∃ X : (a.names q).system.CanonicalFibre a.J,
      (a.names q).Represents a.scope x X) ∧
    ∀ k : a.K, a.Equal q (k +ᵥ x) x ↔ k ∈ H

variable {p q : SumData h t B} {x y : (system (Motion.sumProductAction B d)).Name}

theorem eq_plain (he : a.Equal p x y) : (system (Motion.sumProductAction B d)).atomic.EqF (p, a.scope.val) x y := by
  have h' := he 0
  rw [zero_vadd, zero_vadd] at h'
  obtain ⟨v, hv, h⟩ := h'
  exact (system (Motion.sumProductAction B d)).atomic.eq_mono (show (p, a.scope.val) ≤ (v, a.scope.val) from ⟨hv, le_rfl⟩) h

theorem adm_spin (hx : (a.names p).adm a.scope x) (k : a.K) :
    (a.names p).adm a.scope (k +ᵥ x) :=
  (a.facts p).invisible.adm a.low k.val (R.sub (a.ref.base a.place) k.property) hx

theorem eq_of_adm (hx : (a.names p).adm a.scope x) (hy : (a.names p).adm a.scope y)
    (he : (a.names p).eq a.scope x y) : a.Equal p x y :=
  fun k => (a.facts p).invisible.eq a.low k.val (R.sub (a.ref.base a.place) k.property) hx hy he

theorem eq_iff (hx : (a.names p).adm a.scope x) (hy : (a.names p).adm a.scope y) :
    a.Equal p x y ↔ (system (Motion.sumProductAction B d)).atomic.EqF (p, a.scope.val) x y :=
  ⟨a.eq_plain, fun he => a.eq_of_adm hx hy ⟨p, principal_self p, he⟩⟩

theorem eq_vadd (he : a.Equal p x y) (k : a.K) : a.Equal p (k +ᵥ x) (k +ᵥ y) := by
  intro l
  rw [vadd_vadd, vadd_vadd]
  exact he _

theorem live_vadd {H : Set a.K} (hx : a.Live H p x) (k : a.K) :
    a.Live H p (k +ᵥ x) := by
  intro v hv
  obtain ⟨⟨X, hX⟩, stab⟩ := hx v hv
  refine ⟨⟨_, (a.facts v).invisible.rotated_rep (a.ref.base a.place) a.low k.val
    (R.sub (a.ref.base a.place) k.property) hX⟩, ?_⟩
  intro l
  rw [vadd_vadd, add_comm l, add_vadd, ← stab]
  exact ⟨fun h' => by simpa using a.eq_vadd h' (-k), fun h' => a.eq_vadd h' k⟩

theorem live_iff (H : Set a.K) :
    a.Live H p x ↔ F.AtData a.input a.rank p a.scope.val x ∧
      F.idealAt a.input a.rank a.scope x p = a.J ∧
      F.StableIdeal a.input a.rank a.scope x p ∧
      ∀ q ≤ p, ∀ k : a.K, (system (Motion.sumProductAction B d)).atomic.EqF (q,a.scope.val) (k +ᵥ x) x ↔ k ∈ H := by
  have data {v : SumData h t B} (hx : (a.names v).adm a.scope x) :
      F.AtData a.input a.rank v a.scope.val x := by
    obtain ⟨hl, hr, u, hu, hm⟩ := hx
    exact ⟨hl, hr, (system (Motion.sumProductAction B d)).atomic.mem_mono
      (show (v,a.scope.val) ≤ (u,a.scope.val) from ⟨hu,le_rfl⟩) hm⟩
  constructor
  · intro h'
    have ideal (v) (hv : v ≤ p) : F.idealAt a.input a.rank a.scope x v = a.J := by
      obtain ⟨X, hX⟩ := (h' v hv).1
      exact (F.idealAt_eq_principal a.local_input a.cone (r := a.scope) (data hX.adm)).trans
        (hX.ideal _)
    obtain ⟨X, hX⟩ := (h' p le_rfl).1
    refine ⟨data hX.adm, ideal p le_rfl, fun v hv => (ideal v hv).trans (ideal p le_rfl).symm, ?_⟩
    intro v hv k
    obtain ⟨Y, hY⟩ := (h' v hv).1
    exact (a.eq_iff (a.adm_spin hY.adm k) hY.adm).symm.trans ((h' v hv).2 k)
  · rintro ⟨hx, he, stable, fixed⟩ v hv
    have ha : (a.names v).adm a.scope x := hx.adm (show p ∈ principal v from hv)
    have ideal := F.idealAt_eq_principal a.local_input a.cone (r := a.scope)
      (F.atData_mono hv hx)
    exact ⟨LocalNames.Represents.of_ideal (ideal.symm.trans ((stable v hv).trans he)),
      fun k => (a.eq_iff (a.adm_spin ha k) ha).trans (fixed v hv k)⟩

theorem uniform {H : Set a.K} (hx : a.Live H p x) :
    Reference.Uniform a.names a.J a.scope p x := by
  obtain ⟨ha, he, hs, _⟩ := (a.live_iff H).mp hx
  obtain ⟨f, _, hf⟩ := F.representatives_of_eq a.local_input a.cone ha hs he
  exact ⟨f, fun w hw => hf (principal w) (show w ≤ p from hw)⟩

/-- Condition-level interface for the least-code and stabilizer argument. -/
def codes (b : Cut ↪ B) (H : Set a.K) :
    ConditionCodes (SumData h t B) a.K (system (Motion.sumProductAction B d)).Name (Code h m (system (Motion.sumProductAction B d)).Name) where
  eq := a.Equal
  live := a.Live H
  raw := a.ref.raw b a.names a.J a.scope
  equiv p := {
    refl := fun _ _ => ((a.names p).equiv _).refl _
    symm := fun he k => ((a.names p).equiv _).symm (he k)
    trans := fun h₁ h₂ k => ((a.names p).equiv _).trans (h₁ k) (h₂ k) }
  eq_mono := by
    intro p q x y hqp he k
    obtain ⟨v, hv, h⟩ := he k
    exact ⟨v, show q ≤ v from hqp.trans hv, h⟩
  eq_vadd := fun he k => a.eq_vadd he k
  live_mono := fun hqp hx v hv => hx v (hv.trans hqp)
  live_vadd := fun hx k => a.live_vadd hx k
  raw_mono := fun hqp hx => hx.mono hqp
  raw_dense := fun hx hy => Reference.raw_dense b a.place (a.uniform hx) (a.uniform hy)
  raw_unique := by
    intro p x y x' y' z h₁ h₂
    obtain ⟨k, hk, hl⟩ := h₁.unique a.facts a.low h₂
    obtain ⟨_, _, _, _, u⟩ := h₁
    obtain ⟨_, _, _, _, v⟩ := h₂
    obtain ⟨_, _, hx, hy, _⟩ := u p le_rfl
    obtain ⟨_, _, hx', hy', _⟩ := v p le_rfl
    exact ⟨k, a.eq_of_adm (a.adm_spin hx.adm k) hx'.adm hk,
      a.eq_of_adm (a.adm_spin hy.adm k) hy'.adm hl⟩
  same_stabilizer := fun hx hy k he => ((hy _ le_rfl).2 k).mpr (((hx _ le_rfl).2 k).mp he)

end Row
end
end Halving.Codes
