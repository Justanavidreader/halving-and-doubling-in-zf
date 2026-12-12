/- Paper reference: Halving-and-doubling.latex, §7.
Diagonal codes and the edge rule are invariant under transported presentations. -/

import Halving.CodesPairs
import Halving.OrbitsRotations

/-!
# Transport of the diagonal codes and the matching

The presentations use the same reference diagrams, and hence the same
unplaced name space, heights and sets of allowed sites. The placed diagrams,
the represented sets and the actual fibre rotation groups can all change.

The transport hypotheses concern root bits, marker entries and the
representation of individual names, before taking any orbit codes.
We derive equality of the sets of possible codes in both directions,
equality of the least codes, and invariance of the edge rule of §7.
-/

namespace Halving.Codes.Presentation

open Halving.Cycles Halving.Support

universe u v p q d d' k l x y

variable {I : Type u} {h : I → ℕ} {m : ℕ} {N : Type v} {W : ℕ → Set I}
variable {P : Type p} {Q : Type q} {D : Type d} {D' : Type d'}
variable {K : Type k} {L : Type l} {X : Type x} {Y : Type y}
variable [AddAction (Rotation h) N]
variable [AddCommGroup K] [AddAction K X] [AddCommGroup L] [AddAction L Y]

/-- Transport from one generic to another. A pure permutation gives `g = 0`.
For a simultaneous movement, `g` is the rotation pulled back to the reference
diagram, restricted to the allowed local sites. -/
structure Transport (t : Presentation h m N W P D K X)
    (s : Presentation h m N W Q D' L Y) (e : X ≃ Y) where
  chain : t.chains.Transport s.chains
  shift : ∀ i j, ∃ g : Rotation h, On (W j) g ∧
    (∀ u ∈ W j, s.marker (chain.place i) j u =
      t.marker i j u + reduce (h u) m (g u)) ∧
    ∀ a x, s.rep (chain.place i) j (g +ᵥ a) (e x) ↔ t.rep i j a x

namespace Transport

variable {t : Presentation h m N W P D K X} {s : Presentation h m N W Q D' L Y}
variable {e : X ≃ Y} (H : t.Transport s e)

/-- The rotation used on representatives is absorbed in the local record. -/
theorem atTerm_iff (i : P) (j : ℕ) (x y : X) (c : LocalCode h m N) :
    s.AtTerm (H.chain.place i) j (e x) (e y) c ↔ t.AtTerm i j x y c := by
  obtain ⟨g, hg, hz, move⟩ := H.shift i j
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    refine ⟨-g +ᵥ a, -g +ᵥ b, (move _ _).mp ?_, (move _ _).mp ?_, ?_⟩
    · rwa [vadd_neg_vadd]
    · rwa [vadd_neg_vadd]
    · rw [← record_shift hg hz, vadd_neg_vadd, vadd_neg_vadd, hc]
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨g +ᵥ a, g +ᵥ b, (move _ _).mpr ha, (move _ _).mpr hb,
      hc.trans (record_shift hg hz).symm⟩

include H in
/-- Both directions matter, since it is the *least* code that is selected. -/
theorem describes_iff (x y : X) (c : Code h m N) :
    s.Describes (e x) (e y) c ↔ t.Describes x y c := by
  unfold Describes
  rw [← H.chain.place.exists_congr_right]
  simp only [H.chain.rootsCode_eq, H.atTerm_iff]

variable (φ : K ≃+ L) (he : ∀ g x, e (g +ᵥ x) = φ g +ᵥ e x)
include H φ he

theorem candidates_eq (x y : X) :
    s.candidates (e x) (e y) = t.candidates x y := by
  ext c
  simp only [candidates, Set.mem_ofPred_eq]
  rw [← φ.toEquiv.exists_congr_right]
  change (∃ k, s.Describes (φ k +ᵥ e x) (φ k +ᵥ e y) c) ↔ _
  simp only [← he, H.describes_iff]

variable (r : Code h m N → Code h m N → Prop) [IsWellOrder (Code h m N) r]

/-- The hypothesis on diagonal orbit labels used in `OrbitCode.edge_transport`. -/
theorem code_eq (x y : X) :
    (s.orbitCode r).code (e x) (e y) = (t.orbitCode r).code x y :=
  min_eq IsWellOrder.wf (s.candidates_nonempty _ _) (t.candidates_nonempty _ _)
    (H.candidates_eq φ he x y)

/-- The actual edge predicate is unchanged by transport. No action of the
full symmetry group on the points in a single generic is required. -/
theorem edge_iff (book : OrdinalPairings (Ordinal.type r)) (x y : X) :
    (s.orbitCode r).edge book (e x) (e y) ↔ (t.orbitCode r).edge book x y :=
  (t.orbitCode r).edge_transport book (s.orbitCode r) e φ he (H.code_eq φ he r) x y

end Transport
end Halving.Codes.Presentation
