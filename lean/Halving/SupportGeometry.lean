/- Paper reference: Halving-and-doubling.latex, §3.
The concrete support action supplies the locality geometry of the product. -/

import Halving.SupportPlacement
import Halving.SupportTrigger
import Halving.CyclesSum
import Halving.LocalityTransport

/-!
# The locality hypotheses for the two-sorted group

The input concerning diagrams consists entirely of order and label
properties. The action on the countable assignments, all support
requirements, equivariance of root stabilizers and density of local names
are proved here for this specific forcing presentation.
-/

namespace Halving.Support

open Halving.Locality Halving.Cycles
open scoped Cardinal
noncomputable section
universe u
variable {I S D : Type u} {h : I → ℕ} {t : S → ℕ}

/-- The whole group of rotations on a given root transports together
with the labels. -/
theorem conjugate_Fix (g : Motion h t) (X : Set (I ⊕ S)) :
    (Fix h t X).map (MulAut.conj g).toMonoidHom = Fix h t (g.labels '' X) := by
  have he : g.permI '' indices X = indices (g.labels '' X) := by
    ext i
    change i ∈ g.permI '' indices X ↔ Sum.inl i ∈ g.labels '' X
    rw [Set.mem_image_equiv, Set.mem_image_equiv]
    rfl
  rw [Fix, conjugate_fixOn, he]

variable (B : Type u) [PartialOrder D]
    (d : Motion h t →* (D ≃o D)) (hi : LargeLevels h) (hs : LargeLevels t)
    (labels : D → Set (I ⊕ S)) (small : ∀ r, #(labels r) ≤ ℵ₁)
    (bounded : ∀ r, ∃ n, ∀ l ∈ labels r, level h t l ≤ n)
    (anti : Antitone labels)
    (amalgamate : ∀ {w v₀ v₁ s₀ s₁ z},
      Meets labels s₀ w v₀ → Meets labels s₁ w v₁ → Meets labels z v₀ v₁ →
      ∃ y, y ≤ w ∧ y ≤ v₀ ∧ y ≤ v₁)
    (labels_move : ∀ g r, labels (d g r) = g.labels '' labels r)
    (fixedD : ∀ r g, (∀ l ∈ labels r, g.labels l = l) → d g r = r)

/-- Locality on the product of countable assignments with diagrams. -/
def geometry :
    Geometry (system (Motion.sumProductAction B d)) (I ⊕ S) where
  motion := labelMotions hi hs
  labels := labels
  endpts := endpts I S B
  small := small
  count := endpts_countable
  anti := anti
  amalgamate := amalgamate
  onD := d
  onR := Motion.sumAction h t B
  move g p r := system_move _ g (p,r)
  labels_move := labels_move
  foot_move := sum_foot_move
  cut_move := sum_cut_move
  fixedD := fun {g r} hg => fixedD r g hg.1
  fixedR := fun hg p => fixedR hg p
  rootSupport r := rootSupport (small r) (bounded r)
  openTrigger p r := openTrigger d p r (labels r) (small r) (bounded r) (fixedD r)

local notation "G" => geometry B d hi hs labels small bounded anti amalgamate labels_move fixedD

theorem geometry_equivariant : (G).Equivariant := by
  intro g r k
  change k ∈ Fix h t (labels r) ↔ g * k * g⁻¹ ∈ Fix h t (labels (d g r))
  rw [labels_move, ← conjugate_Fix, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  simp [mul_assoc]

theorem local_dense (cover : ∀ J : Set (I ⊕ S), #J ≤ ℵ₁ →
    (∃ n, ∀ x ∈ J, level h t x ≤ n) → ∀ r : D, ∃ s ≤ r, J ⊆ labels s)
    (σ : (system (Motion.sumProductAction B d)).Name) (r : D) :
    ∃ s ≤ r, (G).Local s σ := by
  obtain ⟨J,L,ha,hf⟩ := name_support _ σ
  obtain ⟨s,hs',hj⟩ := cover J ha.small ha.bounded r
  exact ⟨s, hs', fun g hg => hf g (Fix_le ha (Fix_antitone h t hj hg))⟩

end
end Halving.Support
