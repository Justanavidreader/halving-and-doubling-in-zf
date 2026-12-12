/- Paper reference: Halving-and-doubling.latex, §5.
Countable closure stabilizes the ideal of possible representations under stronger data. -/

import Halving.DiagramsSchedule
import Halving.IdealsGeometry
import Halving.Locality

/-!
# Stabilizing an ideal of representations by a data condition

A descending sequence of data conditions gives an increasing sequence
of lower sets of possible representations. If each is directed, their
union is an ideal. A countable cofinal sequence in this union rules out
strict growth over the first uncountable ordinal. Since the data forcing
is countably closed, this forces stabilization below some condition.
-/

open OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.ForcingQuotient

namespace Halving

universe u v w i j

/-- The geometric input for deciding an entire ideal. -/
def HasCofinalChains (D : Type u) [PartialOrder D] : Prop :=
  ∀ I : Set D, I.Nonempty → IsLowerSet I → DirectedOn (· ≤ ·) I →
    Nonempty (CofinalChain I)

/-- In the product of two prefix charts, take a position of minimum
total level and use countability of the two loop ideals there. -/
theorem hasCofinalChains_of_charts {D : Type u} [PartialOrder D] {h m : D → ℕ}
    {A : D → Type v} {B : D → Type w}
    [∀ r, PartialOrder (A r)] [∀ r, PartialOrder (B r)]
    {T : Type i} {U : Type j} [LinearOrder T] [WellFoundedLT T]
    [LinearOrder U] [WellFoundedLT U] {birthA : ∀ r, A r → T} {birthB : ∀ r, B r → U}
    {loopA : ∀ r, A r → Prop} {loopB : ∀ r, B r → Prop}
    (hh : Antitone h) (hm : Antitone m) (chart : ∀ r : D, PrefixChart r (A r) (B r))
    (leftStages : ∀ r, Diagrams.Stages (birthA r) (loopA r))
    (rightStages : ∀ r, Diagrams.Stages (birthB r) (loopB r))
    (loops : ∀ r s, r ≤ s → h s = h r → m s = m r →
      loopA r ((chart r).coord s).1 ∧ loopB r ((chart r).coord s).2) :
    HasCofinalChains D := by
  intro I hne _ hdir
  have count (r : D) (constant : ∀ s ∈ I, r ≤ s → h s = h r ∧ m s = m r) :
      {s | s ∈ I ∧ r ≤ s}.Countable :=
    (chart r).countable_loops (leftStages r) (rightStages r) hdir
      fun s hs a => loops r s a (constant s hs a).1 (constant s hs a).2
  obtain ⟨c, _, _⟩ := CofinalChain.of_levels hne hdir hh hm (fun r _ => count r)
  exact ⟨c⟩

namespace PartialAssignment

open Diagrams.Schedule Cardinal

variable {ι : Type u} {Val : ι → Type v} {d : PartialAssignment Val}

private theorem bound_stages (f : ℕ → Stage) : ∃ i, ∀ n, f n < i := by
  by_contra! h
  have hall : (Set.univ : Set Stage) ⊆ ⋃ n, Set.Iic (f n) := by
    intro i _
    obtain ⟨n, hn⟩ := h i
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hs := (Set.countable_iUnion (fun n => small (f n))).mono hall
  have hc := mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hs)
  rw [stage_card] at hc
  exact aleph0_lt_aleph_one.not_ge hc

private theorem lower_chain {J : Type} [LinearOrder J] [Countable J]
    (a : J → Set.Iic d) (ha : Antitone a) :
    ∃ b : Set.Iic d, ∀ j, b ≤ a j := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨⟨d, Set.self_mem_Iic⟩, fun j => isEmptyElim j⟩
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat J
    let g : ℕ → J := Nat.rec (f 0) fun n z => max z (f (n + 1))
    have mono : Monotone g := monotone_nat_of_le_succ fun _ => le_max_left _ _
    have hfg (n : ℕ) : f n ≤ g n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _
    have anti : Antitone (fun n => (a (g n)).val) := fun _ _ h => ha (mono h)
    obtain ⟨e, he⟩ := countably_closed _ anti
    refine ⟨⟨e, (he 0).trans (a (g 0)).property⟩, ?_⟩
    intro j
    obtain ⟨n, rfl⟩ := hf j
    exact (he n).trans (ha (hfg n))

/-- Follow any prescribed stronger-condition operation through ω₁ steps. -/
private theorem follow (φ : Set.Iic d → Set.Iic d) (hφ : ∀ e, φ e ≤ e) :
    ∃ f : Stage → Set.Iic d, ∀ i j, i < j → f j ≤ φ (f i) := by
  classical
  have step (i : Stage) (a : ∀ j, j < i → Set.Iic d) :
      ∃ e : Set.Iic d,
        (∀ j k hj hk, j < k → a k hk ≤ φ (a j hj)) → ∀ j hj, e ≤ φ (a j hj) := by
    by_cases h : ∀ j k hj hk, j < k → a k hk ≤ φ (a j hj)
    · have : Countable (Set.Iio i) := ((small i).mono Set.Iio_subset_Iic_self).to_subtype
      let b := fun j : Set.Iio i => φ (a j.val j.property)
      have hb : Antitone b := by
        intro j k hjk
        rcases hjk.eq_or_lt with rfl | hjk
        · exact le_rfl
        · exact (hφ _).trans (h j.val k.val j.property k.property hjk)
      obtain ⟨e, he⟩ := lower_chain b hb
      exact ⟨e, fun _ j hj => he ⟨j, hj⟩⟩
    · exact ⟨⟨d, Set.self_mem_Iic⟩, fun hh => (h hh).elim⟩
  choose nextPoint hnext using step
  have wf : WellFounded ((· < ·) : Stage → Stage → Prop) := wellFounded_lt
  let f : Stage → Set.Iic d := wf.fix nextPoint
  have hf (i : Stage) : ∀ j, j < i → f i ≤ φ (f j) := by
    induction i using wf.induction with
    | h i ih =>
      have eq : f i = nextPoint i (fun j _ => f j) :=
        WellFounded.fix_eq wf nextPoint i
      rw [eq]
      exact hnext _ _ (fun j k _ hk hjk => ih k hk j hjk)
  exact ⟨f, fun i j => hf j i⟩

/-- Some strengthening decides the whole lower set at once. -/
theorem stabilize_ideal {T : Type w} [PartialOrder T] (chains : HasCofinalChains T)
    (A : Set.Iic d → Set T) (anti : Antitone A)
    (ne : ∀ e, (A e).Nonempty) (lower : ∀ e, IsLowerSet (A e))
    (directed : ∀ e, DirectedOn (· ≤ ·) (A e)) :
    ∃ e : Set.Iic d, ∀ c ≤ e, A c = A e := by
  by_contra! h
  choose φ hφ hg using h
  obtain ⟨f, hf⟩ := follow φ hφ
  have mono : Monotone (fun i => A (f i)) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact anti ((hf i j hij).trans (hφ _))
  let U := ⋃ i, A (f i)
  have hn : U.Nonempty := (ne (f (Classical.arbitrary Stage))).mono (Set.subset_iUnion _ _)
  have hl : IsLowerSet U := by
    intro y x hxy hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i, lower _ hxy hi⟩
  have hd : DirectedOn (· ≤ ·) U := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨z, hz, hzx, hzy⟩ :=
      directed (f (max i j)) x (mono (le_max_left i j) hi) y (mono (le_max_right i j) hj)
    exact ⟨z, Set.mem_iUnion.mpr ⟨_, hz⟩, hzx, hzy⟩
  obtain ⟨c⟩ := chains U hn hl hd
  choose k hk using fun n => Set.mem_iUnion.mp (c.seq_mem n)
  obtain ⟨i, hi⟩ := bound_stages k
  have hU : U ⊆ A (f i) := by
    intro x hx
    obtain ⟨n, hxn⟩ := c.cofinal x hx
    exact lower _ hxn (mono (hi n).le (hk n))
  obtain ⟨j, hj⟩ := bound_stages (fun _ => i)
  exact hg (f i) (Set.Subset.antisymm
    ((anti (hf i j (hj 0))).trans ((Set.subset_iUnion (fun n => A (f n)) j).trans hU))
    (anti (hφ _)))

end PartialAssignment

namespace Locality.Geometry

noncomputable section

variable {ι L Γ D : Type u} {Val : ι → Type} [Group Γ] [PartialOrder D]
  {S : SymmetricSystem.{u} (Data Val × D) Γ} (G : Geometry S L)
  {base : D} {X : S.Name} {α : Ordinal.{u}} {x : S.Name} {r : Set.Iic base}
  {d e : Data Val}

/-- Admissibility witnessed at a single product condition. -/
def AtData (X : S.Name) (α : Ordinal.{u}) (d : Data Val) (s : D) (x : S.Name) : Prop :=
  G.Local s x ∧ nameRank x.raw ≤ α ∧ S.atomic.MemF (d, s) x X

theorem AtData.adm {G : Geometry S L} {s : D} (hx : G.AtData X α d s x)
    {F : GenericFilter (Data Val)} (hd : d ∈ F) : G.Admissible F X α s x :=
  ⟨hx.1, hx.2.1, d, hd, hx.2.2⟩

theorem atData_mono {s : D} (h : e ≤ d) (hx : G.AtData X α d s x) :
    G.AtData X α e s x :=
  ⟨hx.1, hx.2.1, S.atomic.mem_mono (show (e, s) ≤ (d, s) from ⟨h, le_rfl⟩) hx.2.2⟩

/-- The positive part of the ideal at a given data condition. The
definition uses actual witnesses, with no quantification over filters. -/
def idealAt (X : S.Name) (α : Ordinal.{u}) (r : Set.Iic base) (x : S.Name)
    (d : Data Val) : Set (Set.Iic base) :=
  {s | ∃ t : Set.Iic base, r ≤ t ∧ s ≤ t ∧ ∃ y : S.Name,
    G.AtData X α d t.val y ∧ S.atomic.EqF (d, r.val) y x}

theorem idealAt_mono (h : e ≤ d) :
    G.idealAt X α r x d ⊆ G.idealAt X α r x e := by
  rintro s ⟨t, hrt, hst, y, hy, he⟩
  exact ⟨t, hrt, hst, y, G.atData_mono h hy, S.atomic.eq_mono
    (show (e, r.val) ≤ (d, r.val) from ⟨h, le_rfl⟩) he⟩

/-- A representation witnessed by a filter is already witnessed at one
condition of that filter. -/
theorem mem_ideal_filter (F : GenericFilter (Data Val))
    (hX : G.Local base X) (hc : G.InCone base)
    (hx : G.Admissible F X α r.val x) (s : Set.Iic base) :
    let A := G.localNames F α hX hc
    s ∈ A.system.ideal r (A.name x hx) ↔
      ∃ d : Data Val, d ∈ F ∧ s ∈ G.idealAt X α r x d := by
  intro A
  constructor
  · rintro ⟨t, hrt, hst, h⟩
    obtain ⟨y, hy, a, ha, heq⟩ := (A.descends_name_iff x hx hrt).mp h
    obtain ⟨b, hb, hm⟩ := hy.2.2
    obtain ⟨d, hd, hda, hdb⟩ := F.directed _ ha _ hb
    exact ⟨d, hd, t, hrt, hst, y, ⟨hy.1, hy.2.1, S.atomic.mem_mono
      (show (OrderDual.ofDual d, t.val) ≤ (b, t.val) from ⟨hdb, le_rfl⟩) hm⟩,
      S.atomic.eq_mono (show (OrderDual.ofDual d, r.val) ≤ (a, r.val) from
        ⟨hda, le_rfl⟩) heq⟩
  · rintro ⟨d, hd, t, hrt, hst, y, hy, heq⟩
    exact ⟨t, hrt, hst, (A.descends_name_iff x hx hrt).mpr
      ⟨y, ⟨hy.1, hy.2.1, d, hd, hy.2.2⟩, d, hd, heq⟩⟩

abbrev principal (d : Data Val) : GenericFilter (Data Val) :=
  Order.Ideal.principal (OrderDual.toDual d)

theorem principal_self (d : Data Val) : d ∈ principal d := show d ≤ d from le_rfl

/-- The positive part coincides with the ideal at the principal filter. -/
theorem idealAt_eq_principal (hX : G.Local base X) (hc : G.InCone base)
    (hx : G.AtData X α d r.val x) :
    let A := G.localNames (principal d) α hX hc
    G.idealAt X α r x d = A.system.ideal r (A.name x (hx.adm (principal_self d))) := by
  intro A
  ext s
  refine Iff.trans ?_ (G.mem_ideal_filter (principal d) hX hc (r := r)
    (hx.adm (principal_self d)) s).symm
  exact ⟨fun hs => ⟨d, principal_self d, hs⟩, fun ⟨e, he, hs⟩ =>
    G.idealAt_mono (show d ≤ e from he) hs⟩

/-- The positive part at one condition is itself an ideal. The
intersection lemma holds for arbitrary filters. -/
theorem idealAt_properties (hX : G.Local base X) (hc : G.InCone base)
    (hx : G.AtData X α d r.val x) :
    (G.idealAt X α r x d).Nonempty ∧ IsLowerSet (G.idealAt X α r x d) ∧
      DirectedOn (· ≤ ·) (G.idealAt X α r x d) := by
  let A := G.localNames (principal d) α hX hc
  have h := G.idealAt_eq_principal hX hc (r := r) hx
  dsimp only at h
  rw [h]
  exact ⟨A.system.ideal_nonempty _, A.system.ideal_lower _, A.system.ideal_directed _⟩

/-- Every stronger data condition has exactly this list of weak positions. -/
def StableIdeal (X : S.Name) (α : Ordinal.{u}) (r : Set.Iic base) (x : S.Name)
    (d : Data Val) : Prop :=
  ∀ e ≤ d, G.idealAt X α r x e = G.idealAt X α r x d

theorem stabilize_name (hX : G.Local base X) (hc : G.InCone base)
    (chains : HasCofinalChains (Set.Iic base)) (hx : G.AtData X α d r.val x) :
    ∃ e ≤ d, G.StableIdeal X α r x e := by
  let A := fun c : Set.Iic d => G.idealAt X α r x c.val
  have props (c : Set.Iic d) := G.idealAt_properties hX hc (r := r) (G.atData_mono c.property hx)
  obtain ⟨e, he⟩ := PartialAssignment.stabilize_ideal chains A (fun _ _ h => G.idealAt_mono h)
    (fun c => (props c).1) (fun c => (props c).2.1) (fun c => (props c).2.2)
  exact ⟨e.val, e.property, fun c hce => he ⟨c, hce.trans e.property⟩ hce⟩

/-- Once stabilized, the ideal computed in any first filter through the
condition is the same ground set. -/
theorem ideal_eq_of_stable (F : GenericFilter (Data Val)) (hd : d ∈ F)
    (hX : G.Local base X) (hc : G.InCone base)
    (hx : G.Admissible F X α r.val x) (stable : G.StableIdeal X α r x d) :
    let A := G.localNames F α hX hc
    A.system.ideal r (A.name x hx) = G.idealAt X α r x d := by
  intro A
  ext s
  refine (G.mem_ideal_filter F hX hc (r := r) hx s).trans ?_
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨c, hce, hcd⟩ := compatible_of_mem F he hd
    exact stable _ hcd ▸ G.idealAt_mono hce h
  · exact fun h => ⟨d, hd, h⟩

end
end Locality.Geometry
end Halving
