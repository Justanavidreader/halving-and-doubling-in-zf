/- Paper reference: Halving-and-doubling.latex, §5.
The construction specializes local representations to pairs of labelled diagrams. -/

import Halving.DiagramsAmalgamation
import Halving.SupportGeometry
import Halving.SupportLayout
import Halving.LocalityFibre
import Halving.LocalityCopy
import Halving.LocalitySmall

open scoped Cardinal

/-!
# Local representations for the labelled diagram product

The cone uses genuine pairs of diagrams. The ambient poset also allows
empty diagrams, and therefore has a top condition. The input on the
category concerns joins, finite mergers and the supply of arrows.
-/

open OAI.PartitionConsistency.ForcingQuotient
open Halving.Support Halving.Codes Halving.Locality

namespace Halving.Diagrams.Levels

noncomputable section
universe u

variable {I J : Type u} {h : I → ℕ} {t : J → ℕ}
  (C : Levels.{u}) (B : Type u)
  (sm : C.SmallArrows 𝔠) (m : C.HasMergers) (hi : Supplies h) (hj : Supplies t)

/-- The product geometry used throughout the locality argument. -/
def localGeometry : Geometry (system (Motion.sumProductAction B (C.onD h t))) (I ⊕ J) :=
  Support.geometry B (C.onD h t) (fun i => hi (h i)) (fun j => hj (t j))
    C.labels (C.labels_small sm) C.labels_bounded C.labels_anti (amalgamate sm m hi hj)
    C.labels_move C.fixedD

local notation "G" => C.localGeometry B sm m hi hj

theorem localGeometry_equivariant : (G).Equivariant :=
  Support.geometry_equivariant B (C.onD h t) (fun i => hi (h i)) (fun j => hj (t j))
    C.labels (C.labels_small sm) C.labels_bounded C.labels_anti (amalgamate sm m hi hj)
    C.labels_move C.fixedD

theorem localGeometry_dense (many : C.ManyArrows 𝔠)
    (σ : (system (Motion.sumProductAction B (C.onD h t))).Name) (r : C.Pair h t) :
    ∃ s ≤ r, (G).Local s σ :=
  Support.local_dense B (C.onD h t) (fun i => hi (h i)) (fun j => hj (t j))
    C.labels (C.labels_small sm) C.labels_bounded C.labels_anti (amalgamate sm m hi hj)
    C.labels_move C.fixedD (cover sm many m hi hj) σ r

theorem localGeometry_cone (joins : C.HasJoins) (q : C.Pair h t) :
    (G).InCone q := fun _ _ _ => inCone joins q

theorem spin_diagram (a : Rotation h) (r : C.Pair h t) :
    C.onD h t (Motion.spin t a) r = r :=
  C.fixedD r _ (by simp)

variable {q : C.Pair h t} {L : Set I}
  {X : (system (Motion.sumProductAction B (C.onD h t))).Name}

/-- The hypotheses on the local representation tables used for coding
are consequences of the actual name action and the marker bound. -/
theorem coneLocalFacts (joins : C.HasJoins) (F : GenericFilter (SumData h t B))
    (hX : (G).Local q X) (qi : q.1 ≠ ⊤) (qj : q.2 ≠ ⊤) (hl : L ⊆ indices (C.labels q))
    (hfix : ∀ a : Rotation h, On Lᶜ a → Motion.spin t a • X = X) (n : ℕ) :
    LocalFacts (coneLayout q qi qj hl) (Motion.sumProductAction B (C.onD h t)) n
      ((G).localNames F (nameRank X.raw) hX (C.localGeometry_cone B sm m hi hj joins q)) :=
  (G).localFacts hX _ _ (C.localGeometry_equivariant B sm m hi hj) rfl
    (fun _ => rfl) (C.spin_diagram) (coneLayout_marker_bound q qi qj hl) hfix n

end

end Halving.Diagrams.Levels
