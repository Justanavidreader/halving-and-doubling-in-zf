/- Paper reference: Halving-and-doubling.latex, §3.
Motions transport names and filters while local tests use restricted data. -/

import Halving.Locality
import Halving.IdealsTransport

/-!
# Transport and restriction of local representations

All product names are transported by a motion when the entire first
filter is transported. Local tests at one diagram only require the
restricted data on that diagram, which is important for rotations
invisible at the marker levels present there.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality

noncomputable section
universe u

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ}

namespace Geometry

variable (G : Geometry S L) {F F' : GenericFilter (Data Val)}
  {α : Ordinal.{u}} {g : Γ} {r s base base' : D} {σ τ X X' : S.Name}

/-- Root stabilizers transport by conjugation. This holds for the
two-sorted motion group by the pointwise stabilizer definition. -/
def Equivariant : Prop :=
  ∀ (g : Γ) (r : D) (k : Γ), k ∈ G.root r ↔ g * k * g⁻¹ ∈ G.root (G.onD g r)

/-- The transported first filter. -/
def Carries (F F' : GenericFilter (Data Val)) (g : Γ) : Prop :=
  ∀ d : Data Val, d ∈ F ↔ G.onR g d ∈ F'

/-- The transport requirement on just one restriction. -/
def PreservesTrace (F F' : GenericFilter (Data Val)) (s : D) (g : Γ) : Prop :=
  ∀ d : Data Val, G.restrict d s ∈ F ↔ G.onR g (G.restrict d s) ∈ F'

theorem carries_trace (h : G.Carries F F' g) (s : D) : G.PreservesTrace F F' s g :=
  fun d => h (G.restrict d s)

theorem trace_weaken (h : G.PreservesTrace F F' s g) (hs : s ≤ r) :
    G.PreservesTrace F F' r g := by
  intro d
  have e := h (G.restrict d r)
  have hcut : G.restrict (G.restrict d r) s = G.restrict d r := by
    apply PartialAssignment.ext
    intro i
    unfold restrict cut
    by_cases hi : G.endpts i ⊆ G.labels s
    · exact PartialAssignment.restrict_val_of_mem _ hi
    · have hi' : ¬ G.endpts i ⊆ G.labels r := fun h => hi (h.trans (G.anti hs))
      rw [PartialAssignment.restrict_val_of_notMem _ hi,
        PartialAssignment.restrict_val_of_notMem _ hi']
  rw [hcut] at e
  exact e

theorem local_iff (hG : G.Equivariant) (g : Γ) (s : D) (σ : S.Name) :
    G.Local s σ ↔ G.Local (G.onD g s) (g • σ) := by
  have act (k : Γ) : (g * k * g⁻¹) • (g • σ) = g • (k • σ) := by
    rw [mul_smul,inv_smul_smul,mul_smul]
  constructor
  · intro h k hk
    let a := g⁻¹ * k * g
    have e : g * a * g⁻¹ = k := by unfold a; group
    have ha : a ∈ G.root s := (hG g s a).mpr (e.symm ▸ hk)
    rw [← e,act,h a ha]
  · intro h k hk
    have e := h _ ((hG g s k).mp hk)
    rw [act] at e
    exact MulAction.injective g e

theorem first_transport {T U : Data Val × D → Prop}
    (h : G.Carries F F' g) (inv : ∀ p, T p ↔ U (S.move g p)) (s : D) :
    First F s T ↔ First F' (G.onD g s) U := by
  constructor
  · rintro ⟨d,hd,ht⟩
    refine ⟨_,(h d).mp hd,?_⟩
    have hu := (inv (d,s)).mp ht
    rwa [G.move] at hu
  · rintro ⟨e,he,hu⟩
    obtain ⟨d,rfl⟩ := (G.onR g).surjective e
    refine ⟨_,(h d).mpr he,(inv _).mpr ?_⟩
    rwa [G.move]

theorem trigger_move (g : Γ) (d : Data Val) (s : D) :
    S.move g (G.trigger d s) = G.trigger (G.onR g d) (G.onD g s) := by
  unfold trigger restrict
  rw [G.move,G.labels_move,G.cut_move]

/-- The statements on either side can be tested using restricted
witnesses, so full transport of the filters is unnecessary. -/
theorem first_iff_of_trace {T U : Data Val × D → Prop}
    (h : G.PreservesTrace F F' s g) (inv : ∀ p, T p ↔ U (S.move g p))
    (hT : Stable S (G.root s) T) (hU : Stable S (G.root (G.onD g s)) U) :
    First F s T ↔ First F' (G.onD g s) U := by
  constructor
  · rintro ⟨d,hd,ht⟩
    have hu := (inv _).mp (G.decision hT le_rfl ht)
    rw [trigger,G.move] at hu
    exact ⟨_,(h d).mp (F.lower (le_cut _ _ _) hd),hu⟩
  · rintro ⟨e,he,hu⟩
    obtain ⟨d,rfl⟩ := (G.onR g).surjective e
    have hu' := G.decision hU le_rfl hu
    rw [← G.trigger_move] at hu'
    refine ⟨G.restrict d s,(h d).mpr ?_,(inv _).mpr hu'⟩
    exact F'.lower ((G.onR g).monotone (le_cut _ _ _)) he

theorem eq_iff_of_trace (hG : G.Equivariant) (h : G.PreservesTrace F F' s g)
    (hσ : G.Local s σ) (hτ : G.Local s τ) :
    EqFirst S F s σ τ ↔ EqFirst S F' (G.onD g s) (g • σ) (g • τ) :=
  G.first_iff_of_trace h (fun p => S.eq_symmetry g p σ τ) (G.stable_eq hσ hτ)
    (G.stable_eq ((G.local_iff hG _ _ _).mp hσ) ((G.local_iff hG _ _ _).mp hτ))

theorem mem_iff_of_trace (hG : G.Equivariant) (h : G.PreservesTrace F F' s g)
    (hσ : G.Local s σ) (hτ : G.Local s τ) :
    MemFirst S F s σ τ ↔ MemFirst S F' (G.onD g s) (g • σ) (g • τ) :=
  G.first_iff_of_trace h (fun p => S.mem_symmetry g p σ τ) (G.stable_mem hσ hτ)
    (G.stable_mem ((G.local_iff hG _ _ _).mp hσ) ((G.local_iff hG _ _ _).mp hτ))

theorem adm_iff_of_trace (hG : G.Equivariant) (h : G.PreservesTrace F F' s g)
    (hX : G.Local s X) (σ : S.Name) :
    G.Admissible F X α s σ ↔ G.Admissible F' (g • X) α (G.onD g s) (g • σ) := by
  unfold Admissible
  rw [← G.local_iff hG,nameRank_smul]
  exact and_congr_right fun hσ => and_congr_right fun _ => G.mem_iff_of_trace hG h hσ hX

/-- The order isomorphism on the diagram cones. The explicit endpoint
equality allows both source and target to use the very same base. -/
def coneIso (h : G.onD g base = base') : Set.Iic base ≃o Set.Iic base' where
  toFun s := ⟨G.onD g s.val, ((G.onD g).monotone s.property).trans_eq h⟩
  invFun s := ⟨(G.onD g).symm s.val, by
    apply (G.onD g).le_iff_le.mp
    rw [OrderIso.apply_symm_apply,h]
    exact s.property⟩
  left_inv _ := Subtype.ext ((G.onD g).symm_apply_apply _)
  right_inv _ := Subtype.ext ((G.onD g).apply_symm_apply _)
  map_rel_iff' := (G.onD g).le_iff_le

/-- Transport on all names between full first-filter presentations.
The induced equivalences of canonical fibres are supplied by
`LocalNames.Transport.canonical`. -/
def transport (hG : G.Equivariant) (h : G.Carries F F' g)
    (hb : G.onD g base = base') (hx : g • X = X') (α : Ordinal.{u})
    (hX : G.Local base X) (hY : G.Local base' X')
    (hc : G.InCone base) (hc' : G.InCone base') :
    LocalNames.Transport (G.localNames F α hX hc) (G.localNames F' α hY hc') where
  diag := G.coneIso hb
  name := MulAction.toPerm g
  adm_iff s σ := by
    have e := G.adm_iff_of_trace (α := α) hG (G.carries_trace h s.val)
      (G.local_mono s.property hX) σ
    rw [hx] at e
    exact e
  eq_iff s x y := G.first_transport h (fun p => S.eq_symmetry g p x y) s.val

end Geometry

end

end Halving.Locality
