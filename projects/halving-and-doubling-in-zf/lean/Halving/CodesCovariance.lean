/- Paper reference: Halving-and-doubling.latex, §7.
Transport of names and data induces covariance of fibre presentations. -/

import Halving.CodesConcrete
import Halving.OrbitsPresentation

/-!
# From motion of concrete data to covariance of the fibre presentations

The generic changes by a pure relabelling followed by a rotation vanishing
on the pins. The induced action of this motion on names and on the local
tests is the only hypothesis about the two name systems. The canonical
fibre equivalence and the rotation group equivalence are those defined
in the ideal and rotation modules.
-/

namespace Halving.Codes

open Halving.Cycles Halving.Support

noncomputable section

universe u v g d w

variable {I : Type u} {S : Type v} {h : I → ℕ} {t : S → ℕ}
variable {G : Type g} [Group G] {D : Type d} [PartialOrder D]
variable {P : Type w} [PartialOrder P] {r : Motion h t →* (P ≃o P)}
variable {L : Set I} {m : ℕ} {R : Layout h t L G D}
variable {A A' : LocalNames D (system r).Name} {B : Set D}

/-- A change of world, in terms of the motion of diagrams and names. -/
structure Passage (R : Layout h t L G D) (T : A.Transport A') where
  k : G
  g : Rotation h
  pins : On Lᶜ g
  diag : ∀ d, T.diag d = R.act k d
  name : ∀ a, T.name a = (Motion.spin t g * R.perm k) • a

/-- With the action and core of the canonical fibre exposed. -/
def Reference.frame (c : Reference R m) (V : LocalFacts R r m A)
    (p : R.Place c.ideal B) (a : I ⊕ S → Cut → Bool) (ha : Function.Injective a)
    (f : Table h t) :
    FibrePresentation h (system r).Name m c.W (A.system.CanonicalFibre B) where
  J := R.core B
  act := V.action (c.base p)
  P := R.Place c.ideal B
  D := D
  presentation := c.presentation V p a ha f

namespace LocalFacts

theorem restrict_placed (V : LocalFacts R r m A) (p : G) (d : D)
    {g : Rotation h} (hg : On Lᶜ g)
    (a : (system r).Name) (x : A.system.CanonicalFibre B) :
    A.Represents (R.act p d) (R.perm p • (restrict (R.available d) g +ᵥ a)) x ↔
      A.Represents (R.act p d) (R.perm p • (g +ᵥ a)) x := by
  rw [push_name, push_name]
  apply V.same_spin
  intro i hi
  rw [Motion.reindex_apply, Motion.reindex_apply]
  apply congrArg _
  have hd : (R.perm p).permI.symm i ∈ indices (R.labels d) := by
    change Sum.inl i ∈ R.labels (R.act p d) at hi
    rw [R.image, Set.mem_image_equiv] at hi
    exact hi
  by_cases hpin : (R.perm p).permI.symm i ∈ L
  · have hn : (R.perm p).permI.symm i ∉ R.available d := fun h' => h'.2 hpin
    rw [restrict_notMem _ hn, hg _ (fun h' => h' hpin)]
  · exact restrict_mem _ ⟨hd, hpin⟩

end LocalFacts

namespace Passage

variable {T : A.Transport A'} (H : Passage R T)

def motion := Motion.spin t H.g * R.perm H.k

/-- The new target ideal is precisely the image ideal. -/
def placement (B : Set D) : R.Place B (T.diag '' B) := by
  refine ⟨H.k, fun d => ?_⟩
  change R.act H.k d ∈ T.diag '' B ↔ d ∈ B
  rw [← H.diag]
  exact ⟨fun ⟨_, hi, he⟩ => T.diag.injective he ▸ hi, Set.mem_image_of_mem _⟩

/-- The action on the common sites is induced by the permutation alone. -/
def rotationEquiv (B : Set D) (m : ℕ) :
    rotationGroup h (R.core B) m ≃+ rotationGroup h (R.core (T.diag '' B)) m :=
  reindexRotationGroup (R.perm H.k).permI (R.perm H.k).levelI
    (R.core_move (H.placement B)) m

theorem push (g : Rotation h) (a : (system r).Name) :
    T.name (g +ᵥ a) = Motion.reindex (R.perm H.k).permI (R.perm H.k).levelI g +ᵥ T.name a := by
  rw [H.name, H.name, push_name]
  rfl

theorem intertwines (V : LocalFacts R r m A) (V' : LocalFacts R r m A')
    (base : ∃ d ∈ B, R.low m d) (base' : ∃ d ∈ T.diag '' B, R.low m d) :
    letI := V.action base
    letI := V'.action base'
    ∀ (g : rotationGroup h (R.core B) m) (x : A.system.CanonicalFibre B),
      T.canonical B (g +ᵥ x) = H.rotationEquiv B m g +ᵥ T.canonical B x := by
  let := V.action base
  let := V'.action base'
  intro g x
  obtain ⟨d, hd, ld⟩ := show ∃ d ∈ B, R.low m d from base
  have ld' : R.low m (T.diag d) := by rw [H.diag]; exact (R.low_move _ _).mpr ld
  obtain ⟨a, ha⟩ := LocalNames.exists_rep hd x
  have moved := (LocalNames.Represents.move_iff T).mpr
    (V.invisible.rotated_rep base ld g.val (R.sub base g.property) ha)
  rw [H.push] at moved
  exact moved.unique (V'.invisible.rotated_rep base' ld' (H.rotationEquiv B m g).val
    (R.sub base' (H.rotationEquiv B m g).property) ((LocalNames.Represents.move_iff T).mpr ha))

/-- The rotation in reference coordinates before deleting inactive sites. -/
def unplaced (p : G) := pull (R.perm (H.k * p)) H.g

theorem unplaced_on (p : G) : On Lᶜ (H.unplaced p) :=
  fun i hi => pull_pin (R.pin _ _ (not_not.mp hi)) (H.pins i hi)

/-- Pullback of a representative through the new placement is exactly the
rotation in the old reference coordinates, modulo changes outside the diagram. -/
theorem move_rep (V' : LocalFacts R r m A') (p : G) (d : D)
    (a : (system r).Name) (x : A.system.CanonicalFibre B) :
    A'.Represents (R.act (H.k * p) d)
        (R.perm (H.k * p) • (restrict (R.available d) (H.unplaced p) +ᵥ a))
        (T.canonical B x) ↔
      A.Represents (R.act p d) (R.perm p • a) x := by
  rw [V'.restrict_placed _ _ (H.unplaced_on p),
    ← LocalNames.Represents.move_iff T, H.diag, H.name, name_vadd r]
  unfold unplaced
  rw [← mul_smul, ← pull_spin, map_mul, map_mul, mul_smul, mul_smul, mul_smul]
  rfl

/-- The chain transport and the simultaneous marker/name shift give
transport of the entire concrete presentation. -/
def transport (c : Reference R m) (V : LocalFacts R r m A) (V' : LocalFacts R r m A')
    (p : R.Place c.ideal B) (p' : R.Place c.ideal (T.diag '' B))
    {a a' : I ⊕ S → Cut → Bool} (ha : Function.Injective a) (ha' : Function.Injective a')
    {f f' : Table h t} (labels : a' = moveLabels H.motion a) (table : f' = moveTable H.motion f) :
    letI := V.action (c.base p)
    letI := V'.action (c.base p')
    (c.presentation V p a ha f).Transport (c.presentation V' p' a' ha' f') (T.canonical B) := by
  subst a' f'
  letI := V.action (c.base p)
  letI := V'.action (c.base p')
  let C := R.rename.transport c.chain p p' (R.rootBits a) (R.rootBits _)
    (R.rootBits_inj ha) (R.rootBits_inj ha') (H.placement B) (R.rootBits_move a H.k H.g)
  refine ⟨C, ?_⟩
  intro i j
  refine ⟨restrict (c.W j) (H.unplaced i.val), on_restrict _ _, ?_, ?_⟩
  · intro u hu
    rw [restrict_mem _ hu]
    exact c.column_shift f H.k i.val H.g j u
  · exact H.move_rep V' i.val (c.chain.seq j)

/-- A change of the generic preserves the frame in precisely the sense
needed for the common ordinal pairing rule. -/
theorem corresponds (c : Reference R m) (V : LocalFacts R r m A) (V' : LocalFacts R r m A')
    (p : R.Place c.ideal B) (p' : R.Place c.ideal (T.diag '' B))
    {a a' : I ⊕ S → Cut → Bool} (ha : Function.Injective a) (ha' : Function.Injective a')
    {f f' : Table h t} (labels : a' = moveLabels H.motion a) (table : f' = moveTable H.motion f) :
    (c.frame V p a ha f).Corresponds (T.canonical B) (c.frame V' p' a' ha' f') :=
  .mk _ (H.rotationEquiv B m) (H.intertwines V V' (c.base p) (c.base p'))
    (H.transport c V V' p p' ha ha' labels table)

end Passage
end
end Halving.Codes
