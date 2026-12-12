/- Paper reference: Halving-and-doubling.latex, §6.1, Lemma 5.
Copying stages on either coordinate yield orbit copies in a canonical fibre. -/

import Halving.OrbitsRotations
import Halving.Copying

/-!
# Copying on the two coordinates of one canonical fibre

The placement geometry on either coordinate is a `Copying.Stage`. Its
concrete fibre is identified with the common fibre by an equivariant
bijection. The trigger data concern individual local names and their
conditions, prior to the choice of codes for the diagonal orbits.
-/

namespace Halving

open AddAction

universe u k x c y d e z a g l b

namespace OrbitCode

variable {K : Type k} {X : Type x} {C : Type c} {Y : Type y}
    [AddCommGroup K] [AddAction K X] [AddAction K Y]
    (c : OrbitCode K X C) (e : X ≃ Y) (he : ∀ (k : K) x, e (k +ᵥ x) = k +ᵥ e x)

include he in
theorem stabilizer_map (x : X) : stabilizer K (e x) = stabilizer K x := by
  ext k
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he, e.injective.eq_iff]

/-- Write the same diagonal codes using another presentation of the same action. -/
def onEquiv : OrbitCode K Y C where
  code y z := c.code (e.symm y) (e.symm z)
  exact_iff y z y' z' := by
    obtain ⟨u, rfl⟩ := e.surjective y
    obtain ⟨v, rfl⟩ := e.surjective z
    obtain ⟨u', rfl⟩ := e.surjective y'
    obtain ⟨v', rfl⟩ := e.surjective z'
    simp only [e.symm_apply_apply, c.exact_iff, ← he, e.injective.eq_iff]

theorem onEquiv_point (x : X) : (c.onEquiv e he).point (e x) = c.point x := by
  simp only [point, onEquiv, e.symm_apply_apply]

theorem onEquiv_fibre (x : X) : (c.onEquiv e he).fibre (e x) = c.fibre x := by
  ext i
  simp only [fibre, Set.mem_ofPred_eq]
  rw [← e.exists_congr_right]
  simp only [c.onEquiv_point, stabilizer_map e he]

end OrbitCode

/-- The data on one side of the copying lemma. The first coordinate
of the stage is the coordinate that is being copied. -/
structure CopySide (K : Type k) (X : Type x) [AddCommGroup K] [AddAction K X] where
  D : Type d
  E : Type e
  [ordD : PartialOrder D]
  [ordE : PartialOrder E]
  Z : D × E → Type z
  A : Type a
  [large : Uncountable A]
  stage : Copying.Stage Z A
  G : Type g
  [groupG : AddCommGroup G]
  [actionG : AddAction G (Z (stage.r, stage.h))]
  [actionK : AddAction K stage.Fibre]
  rotation : stage.Rotations G K
  present : X ≃ stage.Fibre
  equiv : ∀ (k : K) x, present (k +ᵥ x) = k +ᵥ present x
  profile : ∀ x, stage.Missing x → stage.Profile x
  supply : ∀ x, stage.Missing x → Nonempty (Copying.Stage.Supply.{d,e,a,z,g,k,l,b} rotation x)

namespace CopySide

attribute [local instance] ordD ordE large groupG actionG actionK

variable {K : Type k} {X : Type x} {C : Type c}
    [AddCommGroup K] [AddAction K X] (s : CopySide K X)

/-- Failure of representation at the old coordinate. -/
def Missing (x : X) := s.stage.Missing (s.present x)

/-- Marker placements leave each rotation on the common fibre unchanged. -/
def KeepsRotations := ∀ i k, s.rotation.project (s.rotation.pull i k) = k

theorem copies (c : OrbitCode K X C) (x : X) (miss : s.Missing x) :
    Infinite X ∧ ((s.KeepsRotations ∨ stabilizer K x = ⊤) → (c.fibre x).Infinite) := by
  obtain ⟨w⟩ := s.supply _ miss
  obtain ⟨many, same⟩ := Copying.Stage.copyingOfSupply s.rotation
    (c.onEquiv s.present s.equiv) miss (s.profile _ miss) w
  constructor
  · by_contra! hf
    have : Finite s.stage.Fibre := Finite.of_surjective s.present s.present.surjective
    exact many (Set.finite_range _)
  · rw [c.onEquiv_fibre, OrbitCode.stabilizer_map s.present s.equiv] at same
    exact same

/-- The part representable after replacing the specified coordinate. -/
abbrev Old := {x : X // ¬s.Missing x}

end CopySide

open Support

variable {I : Type u} {h : I → ℕ} {J : Set I} {m : ℕ}

/-- Rewrite the level on the homomorphism, avoiding casts on the representations. -/
private theorem exists_step {n : ℕ} (eq : m = n + 1) :
    ∃ φ : rotationGroup h J m →+ rotationGroup h J n,
      φ.range = doubles (rotationGroup h J n) ∧ ∀ g, (φ g).val = g.val := by
  subst m
  exact ⟨rotationStep h J n, rotationStep_range h J n, fun _ => rfl⟩

/-- Data used at a proper ideal. The two replacement tests are allowed
to use different coordinate orders. The old marker level is `n`. -/
structure ReplacementData (h : I → ℕ) (J : Set I) (m : ℕ) (X : Type x)
    [AddAction (rotationGroup h J m) X] where
  bound : ℕ
  bounded : ∀ i ∈ J, h i ≤ bound
  indices : CopySide.{u,x,d,e,z,a,g,l,b} (rotationGroup h J m) X
  markers : CopySide.{u,x,e,d,z,a,g,l,b} (rotationGroup h J m) X
  unchanged : markers.KeepsRotations
  proper : ∀ x, indices.Missing x ∨ markers.Missing x
  n : ℕ
  level : Nonempty markers.Old → m = n + 1
  [oldAction : AddAction (rotationGroup h J n) markers.Old]
  compat : ∀ (g : rotationGroup h J m) (a : rotationGroup h J n), g.val = a.val →
    ∀ y : markers.Old, (a +ᵥ y).val = g +ᵥ y.val

namespace ReplacementData

attribute [local instance] oldAction

variable {X : Type x} [AddAction (rotationGroup h J m) X] {C : Type c}
    (d : ReplacementData h J m X) (code : OrbitCode (rotationGroup h J m) X C)

include d code in
theorem infinite_of_point (x : X) : Infinite X := by
  rcases d.proper x with hi | hs
  · exact (d.indices.copies code x hi).1
  · exact (d.markers.copies code x hs).1

theorem marker (x : X) (hs : d.markers.Missing x) : (code.fibre x).Infinite :=
  (d.markers.copies code x hs).2 (Or.inl d.unchanged)

include d in
theorem fixed (x : X) (hf : stabilizer (rotationGroup h J m) x = ⊤) :
    (code.fibre x).Infinite := by
  rcases d.proper x with hi | hs
  · exact (d.indices.copies code x hi).2 (Or.inr hf)
  · exact d.marker code x hs

include d in
/-- No old group acts on the entire canonical fibre. Only its action on
the points passing the marker replacement test is used. -/
theorem even : code.EvenMultiplicity := by
  by_cases active : Nonempty d.markers.Old
  · obtain ⟨φ, hr, hv⟩ := exists_step (h := h) (J := J) (d.level active)
    let emb : d.markers.Old ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    refine code.evenMultiplicity_of_copies emb φ hr ?_ ?_ (d.fixed code)
      d.bound (rotationGroup_killed d.bounded)
    · exact fun g y => d.compat g (φ g) (hv g).symm y
    · intro x hx
      apply d.marker code
      exact by_contra (fun hs => hx ⟨⟨x, hs⟩, rfl⟩)
  · intro x
    have hx : d.markers.Missing x := by_contra (fun hs => active ⟨⟨x, hs⟩⟩)
    let _ := (d.marker code x hx).to_subtype
    simp [Nat.card_eq_zero_of_infinite]

end ReplacementData
end Halving
