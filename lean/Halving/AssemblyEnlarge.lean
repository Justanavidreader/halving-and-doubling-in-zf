/- Paper reference: Halving-and-doubling.latex, §6.3.
An infinite input has infinitely many representatives after extending the base, assuming
the prescribed data for proper ideals. -/

import Halving.Infinity
import Halving.Locality
import Halving.OrbitsPositive

/-!
# Enlarging the base diagram for an infinite input

A finite cover cannot work at any strengthening. If each local member
can descend to the base after strengthening the data, we can therefore
obtain arbitrarily many distinct representatives at the base. Countable
closure of the data coordinate gives one condition witnessing all these
lower bounds. Otherwise one local member stays in a proper ideal at
every first filter through its condition. Copying applies there.

The choice of the new diagram and the data condition comes *before*
quantifying over the first filters. No simultaneous generic for all
dense subsets of the forcing is used.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving.Locality.Geometry

noncomputable section
universe u v

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {base : D} {d : Data Val} {X : S.Name}

/-- Each local member can be represented at the base on some stronger
data condition, without strengthening the diagram. -/
private def CanDescend (d : Data Val) (base : D) (X : S.Name) : Prop :=
  ∀ e ≤ d, ∀ s ≤ base, ∀ x : S.Name, G.Local s x → nameRank x.raw ≤ nameRank X.raw →
    S.atomic.MemF (e, s) x X → ∃ c ≤ e, ∃ y : S.Name, G.Local base y ∧
      nameRank y.raw ≤ nameRank X.raw ∧ S.atomic.EqF (c, s) x y

/-- The witnesses may change with the requested finite lower bound. -/
private def Room (base : D) (X : S.Name) (e : Data Val) (n : ℕ) : Prop :=
  ∃ f : Fin n → S.Name,
    (∀ i, G.Local base (f i) ∧ nameRank (f i).raw ≤ nameRank X.raw ∧
      S.atomic.MemF (e, base) (f i) X) ∧
    ∀ i j, ∀ c ≤ e, S.atomic.EqF (c, base) (f i) (f j) → i = j

private theorem fresh_member (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hi : S.Forces ![X] (d, base) infiniteSet)
    (hd : G.CanDescend d base X) {n : ℕ} (f : Fin n → S.Name) {e : Data Val} (he : e ≤ d) :
    ∃ a ≤ e, ∃ y : S.Name, G.Local base y ∧ nameRank y.raw ≤ nameRank X.raw ∧
      S.atomic.MemF (a, base) y X ∧
      ∀ i, ∀ c ≤ a, ¬ S.atomic.EqF (c, base) y (f i) := by
  have hno := (forces_infiniteSet_iff S _ _).mp hi (e, base) ⟨he, le_rfl⟩ n f
  push Not at hno
  obtain ⟨z, ⟨b, r⟩, hbr, hz, hapart⟩ := hno
  obtain ⟨k, hk, s, hs, x, hlocal, hrank, hx, hzx⟩ := G.local_member local_dense hz
  have hke := hk.trans hbr.1
  have hsb := hs.trans hbr.2
  obtain ⟨a, ha, y, hy, hr, hxy⟩ := hd k (hke.trans he) s hsb x hlocal hrank.le hx
  have hle : (a, s) ≤ (k, s) := ⟨ha, le_rfl⟩
  have hyX := (S.atomic.mem_congr hxy (S.atomic.eq_refl _ X)).mp (S.atomic.mem_mono hle hx)
  have hb : S.atomic.MemF (a, base) y X :=
    S.atomic.mem_mono (show (a, base) ≤ G.trigger a base from ⟨le_cut _ _ _, le_rfl⟩)
      (G.decision (G.stable_mem hy hX) hsb hyX)
  refine ⟨a, ha.trans hke, y, hy, hr, hb, ?_⟩
  intro i c hc heq
  apply hapart (c, s) ⟨hc.trans (ha.trans hk), hs⟩ i
  exact S.atomic.eq_trans
    (S.atomic.eq_mono (show (c, s) ≤ (a, s) from ⟨hc, le_rfl⟩)
      (S.atomic.eq_trans (S.atomic.eq_mono hle hzx) hxy))
    (S.atomic.eq_mono (show (c, s) ≤ (c, base) from ⟨le_rfl, hsb⟩) heq)

private theorem room_below (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hi : S.Forces ![X] (d, base) infiniteSet)
    (hd : G.CanDescend d base X) (n : ℕ) (e : Set.Iic d) :
    ∃ c : Set.Iic d, c ≤ e ∧ G.Room base X c.val n := by
  induction n with
  | zero =>
    exact ⟨e, le_rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha, f, hf, hj⟩ := ih
    obtain ⟨c, hc, y, hy, hr, hm, hnew⟩ :=
      G.fresh_member local_dense hX hi hd f a.property
    refine ⟨⟨c, hc.trans a.property⟩, hc.trans ha, Fin.cons y f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hy, hr, hm⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(hf i).1, (hf i).2.1,
          S.atomic.mem_mono (show (c, base) ≤ (a.val, base) from ⟨hc, le_rfl⟩) (hf i).2.2⟩
    · intro i j p hp hij
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
      · rfl
      · exact (hnew _ p hp hij).elim
      · exact (hnew _ p hp (S.atomic.eq_symm hij)).elim
      · exact congrArg Fin.succ (hj _ _ p (hp.trans hc) hij)

private theorem infinite_at_base (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hc : G.InCone base)
    (hi : S.Forces ![X] (d, base) infiniteSet) (hd : G.CanDescend d base X) :
    ∃ c ≤ d, ∀ F : GenericFilter (Data Val), c ∈ F →
      Infinite ((G.localNames F (nameRank X.raw) hX hc).Rep ⊤) := by
  classical
  choose step hstep using G.room_below local_dense hX hi hd
  let seq : ℕ → Set.Iic d := Nat.rec ⟨d, Set.self_mem_Iic⟩ step
  have anti : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le (fun n => (hstep n (seq n)).1)
  obtain ⟨c, hc'⟩ := PartialAssignment.countably_closed _ anti
  refine ⟨c, hc' 0, ?_⟩
  intro F hF
  let A := G.localNames F (nameRank X.raw) hX hc
  by_contra! hf
  let := Fintype.ofFinite (A.Rep ⊤)
  let n := Fintype.card (A.Rep ⊤)
  obtain ⟨f, hm, hdiff⟩ := (hstep (n + 1) (seq (n + 1))).2
  have hle : c ≤ (step (n + 1) (seq (n + 1))).val := hc' (n + 2)
  have adm (i : Fin (n + 1)) : A.adm ⊤ (f i) :=
    ⟨(hm i).1, (hm i).2.1, _, F.lower hle hF, (hm i).2.2⟩
  have inj : Function.Injective (fun i => A.name (f i) (adm i)) := by
    intro i j hij
    obtain ⟨b, hb, heq⟩ := (A.name_eq (adm i) (adm j)).mp hij
    obtain ⟨a, hab, hac⟩ := compatible_of_mem F hb hF
    exact hdiff i j a (hac.trans hle) (S.atomic.eq_mono
      (show (a, base) ≤ (b, base) from ⟨hab, le_rfl⟩) heq)
  have hn : n + 1 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  exact Nat.not_succ_le_self _ hn

/-- One stronger product condition works simultaneously at all first
filters containing its data. In the second alternative, the single member
that cannot descend to the base has a proper representation ideal. -/
theorem enlarge_or_proper (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hc : G.InCone base) (hi : S.Forces ![X] (d, base) infiniteSet) :
    ∃ c ≤ d, ∃ r : Set.Iic base, ∀ F : GenericFilter (Data Val), c ∈ F →
      let A := G.localNames F (nameRank X.raw) hX hc
      Infinite (A.Rep r) ∨ ∃ u : A.Rep r, A.system.ideal r u ≠ Set.univ := by
  by_cases hd : G.CanDescend d base X
  · obtain ⟨c, hcd, h⟩ := G.infinite_at_base local_dense hX hc hi hd
    exact ⟨c, hcd, ⊤, fun F hF => Or.inl (h F hF)⟩
  unfold CanDescend at hd
  push Not at hd
  obtain ⟨c, hcd, s, hs, x, hx, hrank, hm, hno⟩ := hd
  let r : Set.Iic base := ⟨s, hs⟩
  refine ⟨c, hcd, r, ?_⟩
  intro F hF
  let A := G.localNames F (nameRank X.raw) hX hc
  have ha : A.adm r x := ⟨hx, hrank, c, hF, hm⟩
  refine Or.inr ⟨A.name x ha, ?_⟩
  intro he
  have htop : ⊤ ∈ A.system.ideal r (A.name x ha) := he.symm ▸ Set.mem_univ _
  have desc := (A.system.descends_iff (A.name x ha) le_top).mpr htop
  obtain ⟨y, hy, e, heF, heq⟩ := (A.descends_name_iff x ha le_top).mp desc
  obtain ⟨a, hac, hae⟩ := compatible_of_mem F hF heF
  exact hno a hac y hy.1 hy.2.1
    (S.atomic.eq_symm (S.atomic.eq_mono (show (a, s) ≤ (e, s) from ⟨hae, le_rfl⟩) heq))

/-- A proper ideal is enough, without assuming that the largest fibre
is infinite. The bound on the names is unchanged by enlargement. -/
theorem enlarge_of_copies {I : Type u} {h : I → ℕ} {N : Type v}
    [AddAction (Support.Rotation h) N] (orders : GroundOrders h N)
    (local_dense : ∀ (σ : S.Name) (r : D), ∃ s ≤ r, G.Local s σ)
    (hX : G.Local base X) (hc : G.InCone base) (hi : S.Forces ![X] (d, base) infiniteSet) :
    ∃ c ≤ d, ∃ r : Set.Iic base, ∀ F : GenericFilter (Data Val), c ∈ F →
      ∀ t : RotationTables h N (G.representation F hX hc), t.Proper →
        Infinite ((G.localNames F (nameRank X.raw) hX hc).Rep r) := by
  obtain ⟨c, hcd, r, h⟩ := G.enlarge_or_proper local_dense hX hc hi
  refine ⟨c, hcd, r, ?_⟩
  intro F hF t proper
  rcases h F hF with h | ⟨u, hu⟩
  · exact h
  let A := G.localNames F (nameRank X.raw) hX hc
  let e := A.system.toCanonical (A.system.self_mem u)
  let x := e ⟨u, rfl⟩
  obtain ⟨copies⟩ := proper _ hu ⟨x⟩
  let _ := (t.frame _ ⟨x⟩).infinite_at_proper orders copies x
  exact Infinite.of_injective (fun y => (e.symm y).val)
    (Subtype.val_injective.comp e.symm.injective)

/-- After enlargement one may choose any new base below this diagram.
At that base the quotient uses exactly the same admissibility and
equality relations as at the corresponding position in the old cone. -/
theorem infinite_after_rebase (F : GenericFilter (Data Val))
    (hX : G.Local base X) (hc : G.InCone base) {r : Set.Iic base}
    (hr : Infinite ((G.localNames F (nameRank X.raw) hX hc).Rep r))
    {s : D} (hs : s ≤ r.val) (hscone : G.InCone s) :
    Infinite ((G.localNames F (nameRank X.raw)
      (G.local_mono (hs.trans r.property) hX) hscone).Rep ⊤) := by
  let A := G.localNames F (nameRank X.raw) hX hc
  have a : (⟨s, hs.trans r.property⟩ : Set.Iic base) ≤ r := hs
  exact Infinite.of_injective _ (A.incl_injective a)

end
end Halving.Locality.Geometry
