/- Paper reference: Halving-and-doubling.latex, §3.
Pure permutations fixing a base act on its cone of diagram pairs. -/

import Halving.DiagramsAction
import Halving.SupportLocal
import Halving.CodesMotion

/-!
# Placements and roots below a diagram pair

Below a base with two nonempty diagrams there are no artificial top
coordinates. The identity labels recover each weaker diagram in the
same cone. Here the placement group is exactly the pure permutations
fixing the base, and the action on the cone restricts the diagram action.
-/

namespace Halving.Diagrams.Levels

open Halving.Support Halving.Codes
noncomputable section
universe u
variable {I S : Type u} {h : I → ℕ} {t : S → ℕ} {C : Levels.{u}}

/-- All placements preserving the original diagram pair. -/
abbrev Placements (q : C.Pair h t) := purePerms h t (C.labels q)

theorem placements_fix (q : C.Pair h t) (g : Placements q) : C.onD h t g.val q = q :=
  C.fixedD q _ g.property.2

/-- Restrict the relabelling action to the cone below a fixed diagram pair. -/
def coneAction (q : C.Pair h t) : Placements q →* (Set.Iic q ≃o Set.Iic q) where
  toFun g :=
    { toEquiv := (C.onD h t g.val).toEquiv.subtypeEquiv (fun r => by
        change r ≤ q ↔ C.onD h t g.val r ≤ q
        exact (C.onD h t g.val).le_iff_le.symm.trans
          (by rw [placements_fix q g]))
      map_rel_iff' := fun {_ _} => (C.onD h t g.val).le_iff_le }
  map_one' := by
    apply OrderIso.ext; funext r
    exact Subtype.ext (show C.onD h t 1 r.val = r.val from by rw [map_one]; rfl)
  map_mul' g k := by
    apply OrderIso.ext; funext r
    apply Subtype.ext
    change C.onD h t (g.val * k.val) r.val = C.onD h t g.val (C.onD h t k.val r.val)
    rw [map_mul]; rfl

@[simp] theorem coneAction_val (q : C.Pair h t) (g : Placements q) (r : Set.Iic q) :
    (coneAction q g r).val = C.onD h t g.val r.val := rfl

namespace Condition

/-- The root of a nonempty condition. -/
def namedRoot (p : C.Condition h) (hp : p ≠ ⊤) : I := (p.untop hp).root

theorem namedRoot_mem (p : C.Condition h) (hp : p ≠ ⊤) : namedRoot p hp ∈ labels p := by
  have he := (p.untop hp).root_mem
  rw [← labels_coe, WithTop.coe_untop] at he
  exact he

theorem namedRoot_inj {p a b : C.Condition h} (hp : p ≠ ⊤) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hpa : p ≤ a) (hpb : p ≤ b) (he : namedRoot a ha = namedRoot b hb) : a = b := by
  have he' := (p.untop hp).root_injective (WithTop.untop_mono ha hp hpa)
    (WithTop.untop_mono hb hp hpb) he
  simpa only [WithTop.coe_untop] using
    congrArg (fun z : C.Diagram h => (z : C.Condition h)) he'

theorem namedRoot_level {p a : C.Condition h} (hp : p ≠ ⊤) (ha : a ≠ ⊤)
    (hpa : p ≤ a) : h (namedRoot a ha) ≤ h (namedRoot p hp) := by
  rw [namedRoot, namedRoot, (p.untop hp).root_level, (a.untop ha).root_level]
  exact Diagram.level_anti (WithTop.untop_mono ha hp hpa)

theorem le_namedRoot {p : C.Condition h} (hp : p ≠ ⊤) (i : I) (hi : i ∈ labels p) :
    h i ≤ h (namedRoot p hp) := by
  rw [namedRoot, (p.untop hp).root_level]
  apply (p.untop hp).bound i
  rwa [← labels_coe, WithTop.coe_untop]

theorem namedRoot_move (π : Equiv.Perm I) (hp : ∀ i, h (π i) = h i)
    {r : C.Condition h} (hr : r ≠ ⊤) (hr' : rename C π hp r ≠ ⊤) :
    namedRoot (rename C π hp r) hr' = π (namedRoot r hr) := by
  induction r using WithTop.recTopCoe with
  | top => exact (hr rfl).elim
  | coe r => rfl

end Condition

variable (q : C.Pair h t) (hi : q.1 ≠ ⊤) (hs : q.2 ≠ ⊤)
  {L : Set I} (hl : L ⊆ indices (C.labels q))

/-- The actual two roots used as address labels in the code argument. -/
def coneRoot (r : Set.Iic q) : I × S :=
  (Condition.namedRoot r.val.1 (ne_top_of_le_ne_top hi r.property.1),
   Condition.namedRoot r.val.2 (ne_top_of_le_ne_top hs r.property.2))

theorem coneRoot_inj (r : Set.Iic q) : Set.InjOn (coneRoot q hi hs) (Set.Ici r) := by
  intro a ha b hb he
  apply Subtype.ext
  apply Prod.ext
  · exact Condition.namedRoot_inj (ne_top_of_le_ne_top hi r.property.1)
      (ne_top_of_le_ne_top hi a.property.1) (ne_top_of_le_ne_top hi b.property.1)
      ha.1 hb.1 (congrArg Prod.fst he)
  · exact Condition.namedRoot_inj (ne_top_of_le_ne_top hs r.property.2)
      (ne_top_of_le_ne_top hs a.property.2) (ne_top_of_le_ne_top hs b.property.2)
      ha.2 hb.2 (congrArg Prod.snd he)

/-- The coding layout of the concrete diagram cone. -/
def coneLayout : Layout h t L (Placements q) (Set.Iic q) where
  perm := (Placements q).subtype
  pure g := g.property.1
  pin g _ he := purePerms_pin g (hl he)
  act := coneAction q
  labels r := C.labels r.val
  anti := fun _ _ hr => C.labels_anti hr
  image g r := C.labels_move g.val r.val
  agree g k r := Subtype.ext_iff.trans (C.onD_agree g.val k.val r.val)
  root := coneRoot q hi hs
  recover := coneRoot_inj q hi hs
  marker_anti a b hab := Condition.namedRoot_level
    (ne_top_of_le_ne_top hs a.property.2) (ne_top_of_le_ne_top hs b.property.2) hab.2
  root_mem r := (C.inr_mem_labels _ _).mpr (Condition.namedRoot_mem r.val.2 _)
  root_move g r := Prod.ext
    (Condition.namedRoot_move g.val.permI g.val.levelI (ne_top_of_le_ne_top hi r.property.1)
      (ne_top_of_le_ne_top hi (coneAction q g r).property.1))
    (Condition.namedRoot_move g.val.permS g.val.levelS (ne_top_of_le_ne_top hs r.property.2)
      (ne_top_of_le_ne_top hs (coneAction q g r).property.2))

theorem coneLayout_marker_bound (r : Set.Iic q) (s : S)
    (hsr : Sum.inr s ∈ (coneLayout q hi hs hl).labels r) :
    t s ≤ t ((coneLayout q hi hs hl).root r).2 :=
  Condition.le_namedRoot (ne_top_of_le_ne_top hs r.property.2) s
    ((C.inr_mem_labels _ _).mp hsr)

end
end Halving.Diagrams.Levels
