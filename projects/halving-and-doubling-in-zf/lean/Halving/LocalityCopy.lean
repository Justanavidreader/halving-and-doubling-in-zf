/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Countably many rotations of a name suffice to certify its local stabilizer. -/

import Halving.LocalityTests
import Halving.LocalityRotations

/-!
# One witness for all rotations of a placed name

A name has countably many exceptional sites. All of its rotations are
therefore represented by a countable family, even if the rotation group
is uncountable. Combining these tests with the successful representation
positions certifies the entire local stabilizer before inclusion.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Codes Halving.Copying

namespace Halving.Locality

noncomputable section
universe u v

variable {I S B D : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] {d : Motion h t →* (D ≃o D)}

abbrev RestrictedRotations (σ : (system (Motion.sumProductAction B d)).Name) :=
  {a : Rotation h // On (exceptional h Set.univ σ) a}

theorem restricted_countable (σ : (system (Motion.sumProductAction B d)).Name) : Countable (RestrictedRotations σ) :=
  countable_rotations _ (name_exceptional_countable _ _ σ)

def partners (σ : (system (Motion.sumProductAction B d)).Name) (a : RestrictedRotations σ) : (system (Motion.sumProductAction B d)).Name := a.val +ᵥ σ

theorem partners_cover (σ : (system (Motion.sumProductAction B d)).Name) (a : Rotation h) :
    ∃ b : RestrictedRotations σ, partners σ b = a +ᵥ σ :=
  ⟨⟨Support.restrict (exceptional h Set.univ σ) a,on_restrict _ _⟩,
    restrict_exceptional_vadd σ (W := Set.univ) (by simp)⟩

namespace Geometry

variable (G : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)) {F : GenericFilter (SumData h t B)}
  {Z : Type v} {α : Ordinal.{u}} {s : D} {X σ : (system (Motion.sumProductAction B d)).Name} {u : Z → D}

abbrev rotationTests (X : (system (Motion.sumProductAction B d)).Name) (α : Ordinal.{u}) (s : D) (σ : (system (Motion.sumProductAction B d)).Name) (u : Z → D) :=
  G.copyTests X α s σ u (partners σ)

theorem rotationTests_dense
    (hc : {z | G.RepresentsAt F X α s (u z) σ}.Countable) :
    Dense (testSet (G.rotationTests X α s σ u) (observed (G.rotationTests X α s σ u) F)) := by
  have := restricted_countable σ
  exact G.copyTests_dense hc

/-- The single witness transfers the local stabilizer for *every*
rotation, including simultaneous rotations at arbitrary sets of finitely
many sites. The placed action is the transported action, so the same
formula applies whether indices or markers were copied. -/
theorem rotation_witness (hG : G.Equivariant) (ha : G.Admissible F X α s σ)
    (hX : G.Local s X) (hu : ∀ z, s ≤ u z) (hXu : ∀ z, G.Local (u z) X)
    (hs : ∀ a : Rotation h, d (Motion.spin t a) s = s)
    (met : ∃ p : SumData h t B, p ∈ F ∧
      p ∈ testSet (G.rotationTests X α s σ u) (observed (G.rotationTests X α s σ u) F)) :
    ∃ p : SumData h t B, p ∈ F ∧ ∀ (g : Motion h t) (F' : GenericFilter (SumData h t B)),
      G.onR g (G.restrict p s) ∈ F' →
      G.Admissible F' (g • X) α (G.onD g s) (g • σ) ∧
      (∀ z, G.RepresentsAt F X α s (u z) σ ↔
        G.RepresentsAt F' (g • X) α (G.onD g s) (G.onD g (u z)) (g • σ)) ∧
      (∀ a : Rotation h, EqFirst (system (Motion.sumProductAction B d)) F s (a +ᵥ σ) σ ↔
        EqFirst (system (Motion.sumProductAction B d)) F' (G.onD g s) (g • (a +ᵥ σ)) (g • σ)) := by
  have local_rot (b : RestrictedRotations σ) : G.Local s (partners σ b) := by
    have loc := (G.local_iff hG (Motion.spin t b.val) s σ).mp ha.1
    rw [(G.sum_action _ ⊤ s).2,hs] at loc
    exact loc
  obtain ⟨p,hp,w⟩ := G.copy_witness hG ha hX hu hXu local_rot met
  refine ⟨p,hp,?_⟩
  intro g F' hw
  obtain ⟨ha',hr',he'⟩ := w g F' hw
  refine ⟨ha',hr',?_⟩
  intro a
  obtain ⟨b,hb⟩ := partners_cover σ a
  rw [← hb]
  exact he' b

end Geometry

end

end Halving.Locality
