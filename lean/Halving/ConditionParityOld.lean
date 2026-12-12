/- Paper reference: Halving-and-doubling.latex, §6.
The larger rotation group acts on names local at the old marker diagram. -/

import Halving.ConditionParity
import Halving.CodesRow
import Halving.LocalityCopy
import Halving.LocalityTrace

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes.Row

noncomputable section
universe u

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m n : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)} (a : Row F R m)


/-- The old-marker diagram at each position keeps exactly its indices. -/
structure OldMarkerChart (n : ℕ) where
  strip : Set.Iic base → D
  intersection : ∀ u, a.scope ≤ u → Meets F.labels (strip u) u.val (strip a.scope)
  input_local : ∀ u, a.scope ≤ u → F.Local (strip u) a.input
  low : ∀ s, Sum.inr s ∈ F.labels (strip a.scope) → t s ≤ n
  equivariant : F.Equivariant
  endpts_eq : F.endpts = Support.endpts I S B
  fixes_diagram : ∀ (g : Rotation h) u, d (Motion.spin t g) u = u
  fixes_input : ∀ g : Rotation h, On Lᶜ g → Motion.spin t g • a.input = a.input
  bound : ℕ
  bounded : ∀ i ∈ R.core a.J, h i ≤ bound

abbrev OldGroup (a : Row F R m) (n : ℕ) := rotationGroup h (R.core a.J) n

namespace OldMarkerChart

variable {a} (M : a.OldMarkerChart n)

abbrev OldName := {x : (system (Motion.sumProductAction B d)).Name // F.Local (M.strip a.scope) x}

variable {p q : SumData h t B} {x y : (system (Motion.sumProductAction B d)).Name}

private theorem scope_le_strip : a.scope.val ≤ M.strip a.scope :=
  (M.intersection a.scope le_rfl).left

include M in
private theorem spin_diagram (g : Rotation h) (u : D) :
    F.onD (Motion.spin t g) u = u :=
  (F.sum_action _ ⊤ u).2.trans (M.fixes_diagram _ _)

include M in
private theorem spin_local {u : D} (hx : F.Local u x) (g : Rotation h) :
    F.Local u (g +ᵥ x) := by
  have e := (F.local_iff M.equivariant (Motion.spin t g) u x).mp hx
  simpa only [M.spin_diagram, ← name_vadd] using e

instance : AddAction (a.OldGroup n) M.OldName where
  vadd g x := ⟨g +ᵥ x.val, M.spin_local x.property g.val⟩
  zero_vadd x := Subtype.ext (zero_vadd _ x.val)
  add_vadd g k x := Subtype.ext (add_vadd g k x.val)

private theorem unpinned (g : a.OldGroup n) : g.val ∈ rotationGroup h Lᶜ n := by
  obtain ⟨u, hu, _⟩ := a.ref.base a.place
  obtain ⟨z, hz, he⟩ := g.property
  exact ⟨z, On.mono hz (fun _ hi => (R.core_subset hu hi).2), he⟩

private theorem trace (g : a.OldGroup n) :
    F.PreservesTrace (principal p) (principal p) (M.strip a.scope) (Motion.spin t g.val) := by
  intro e
  rw [(F.sum_action _ _ (M.strip a.scope)).1]
  unfold Geometry.restrict
  rw [M.endpts_eq, spin_fixes_cut (unpinned g) M.low]

private theorem on_strip_eq (g : a.OldGroup n)
    (hx : F.Local (M.strip a.scope) x) (hy : F.Local (M.strip a.scope) y) :
    EqFirst (system (Motion.sumProductAction B d)) (principal p) a.scope.val x y ↔
      EqFirst (system (Motion.sumProductAction B d)) (principal p) a.scope.val (g +ᵥ x) (g +ᵥ y) := by
  have step := F.eq_iff_of_trace M.equivariant (M.trace (p := p) g) hx hy
  rw [M.spin_diagram, ← name_vadd, ← name_vadd] at step
  exact (F.first_iff (F.stable_eq hx hy) M.scope_le_strip).trans
    (step.trans (F.first_iff (F.stable_eq (M.spin_local hx g.val)
      (M.spin_local hy g.val)) M.scope_le_strip).symm)

private theorem adm_of_old (ha : F.Admissible (principal p) a.input a.rank (M.strip a.scope) x) :
    (a.names p).adm a.scope x :=
  ⟨F.local_mono M.scope_le_strip ha.1, ha.2.1, memFirst_mono M.scope_le_strip ha.2.2⟩

private theorem adm_spin (g : a.OldGroup n)
    (hx : F.Local (M.strip a.scope) x) (ha : (a.names p).adm a.scope x) :
    (a.names p).adm a.scope (g +ᵥ x) := by
  have hX := M.input_local a.scope le_rfl
  have hold : F.Admissible (principal p) a.input a.rank (M.strip a.scope) x :=
    ⟨hx, ha.2.1, (F.first_iff (F.stable_mem hx hX) M.scope_le_strip).mp ha.2.2⟩
  have hh := (F.adm_iff_of_trace M.equivariant (M.trace (p := p) g) hX x).mp hold
  rw [M.spin_diagram, M.fixes_input _ (on_of_mem_rotationGroup (unpinned g)), ← name_vadd] at hh
  exact M.adm_of_old hh

private theorem adm_data (ha : (a.names p).adm a.scope x) :
    F.AtData a.input a.rank p a.scope.val x := by
  obtain ⟨hl, hr, e, he, hm⟩ := ha
  have hp : (p, a.scope.val) ≤ (e, a.scope.val) := ⟨he, le_rfl⟩
  exact ⟨hl, hr, (system (Motion.sumProductAction B d)).atomic.mem_mono hp hm⟩

/-- Intersecting with the old marker diagram reduces each representation
test to the original markers and the indicated index diagram. -/
theorem represents_iff_strip {u : Set.Iic base} (hu : a.scope ≤ u)
    (hx : F.Local (M.strip a.scope) x) :
    F.RepresentsAt (principal p) a.input a.rank a.scope.val u.val x ↔
      F.RepresentsAt (principal p) a.input a.rank (M.strip a.scope) (M.strip u) x := by
  have meet := M.intersection u hu
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, hz, hzr, hez, hex⟩ := F.intersection meet hu M.scope_le_strip hy.1 hx he
    have hm := (F.first_iff (F.stable_mem hz (M.input_local u hu)) meet.left).mp
      (memFirst_of_eq hez hy.2.2)
    exact ⟨z, ⟨hz, hzr.trans hy.2.1, hm⟩, hex⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, ⟨F.local_mono meet.left hz.1, hz.2.1, memFirst_mono meet.left hz.2.2⟩,
      eqFirst_mono M.scope_le_strip he⟩

private theorem represents_spin (g : a.OldGroup n) {u : Set.Iic base} (hu : a.scope ≤ u)
    (hx : F.Local (M.strip a.scope) x) :
    F.RepresentsAt (principal p) a.input a.rank a.scope.val u.val x ↔
      F.RepresentsAt (principal p) a.input a.rank a.scope.val u.val (g +ᵥ x) := by
  have hrot : F.Local (M.strip a.scope) (g +ᵥ x) := M.spin_local hx g.val
  rw [M.represents_iff_strip hu hx, M.represents_iff_strip hu hrot]
  have e := F.representsAt_iff (α := a.rank) M.equivariant (M.trace (p := p) g)
    (M.fixes_input _ (on_of_mem_rotationGroup (unpinned g)))
    (M.input_local u hu) (M.intersection u hu).right hx
  rw [M.spin_diagram, M.spin_diagram, ← name_vadd] at e
  exact e

private theorem ideal_spin (g : a.OldGroup n)
    (hx : F.Local (M.strip a.scope) x) (ha : (a.names p).adm a.scope x) :
    F.idealAt a.input a.rank a.scope (g +ᵥ x) p = F.idealAt a.input a.rank a.scope x p := by
  have ha' := M.adm_spin g hx ha
  rw [F.idealAt_eq_principal a.local_input a.cone (adm_data ha'),
    F.idealAt_eq_principal a.local_input a.cone (adm_data ha)]
  ext s
  rw [F.mem_ideal_iff a.local_input a.cone _, F.mem_ideal_iff a.local_input a.cone _]
  exact exists_congr fun u => and_congr_right fun hu =>
    and_congr_right fun _ => (M.represents_spin g hu hx).symm

/-- The old rotation preserves membership, the entire availability ideal,
and the stabilizer of the newer rotation group. -/
theorem live_spin {T : Set a.K} (g : a.OldGroup n) (hx : F.Local (M.strip a.scope) x)
    (hl : a.Live T p x) : a.Live T p (g +ᵥ x) := by
  obtain ⟨_, ideal, stable, stab⟩ := (a.live_iff T).mp hl
  have adm {q : SumData h t B} (hq : q ≤ p) : (a.names q).adm a.scope x := by
    obtain ⟨z, hz⟩ := (hl q hq).1
    exact hz.adm
  have ideal' {q : SumData h t B} (hq : q ≤ p) :
      F.idealAt a.input a.rank a.scope (g +ᵥ x) q = a.J := by
    rw [M.ideal_spin g hx (adm hq)]
    exact (stable q hq).trans ideal
  refine (a.live_iff T).mpr ⟨adm_data (M.adm_spin g hx (adm le_rfl)), ideal' le_rfl,
    fun q hq => (ideal' hq).trans (ideal' le_rfl).symm, ?_⟩
  intro q hq k
  have hk : F.Local (M.strip a.scope) (k +ᵥ x) := M.spin_local hx k.val
  have e := M.on_strip_eq (p := q) g hk hx
  have commute : g +ᵥ (k +ᵥ x) = k +ᵥ (g +ᵥ x) := by
    change g.val +ᵥ (k.val +ᵥ x) = k.val +ᵥ (g.val +ᵥ x)
    rw [← add_vadd, ← add_vadd, add_comm]
  rw [commute] at e
  rw [← stab q hq k]
  constructor
  · intro he
    exact a.eq_plain (a.eq_of_adm (a.adm_spin (adm hq) k) (adm hq)
      (e.mpr ⟨q, principal_self q, he⟩))
  · intro he
    have ha := M.adm_spin g hx (adm hq)
    exact a.eq_plain (a.eq_of_adm (a.adm_spin ha k) ha (e.mp ⟨q, principal_self q, he⟩))

private theorem live_of_equal (b : Cut ↪ B) {T : Set a.K}
    (hx : a.Live T p x) (hy : (a.names p).adm a.scope y)
    (he : EqFirst (system (Motion.sumProductAction B d)) (principal p) a.scope.val y x) :
    a.Live T p y := by
  intro q hq
  obtain ⟨⟨z, hz⟩, hs⟩ := hx q hq
  obtain ⟨u, hu, he⟩ := he
  have hu' : u ∈ principal q := hq.trans hu
  obtain ⟨v, hv, hm⟩ := hy.2.2
  have hv' : v ∈ principal q := hq.trans hv
  have hy' : (a.names q).adm a.scope y := ⟨hy.1, hy.2.1, v, hv', hm⟩
  have eq' : a.Equal q y x := a.eq_of_adm hy' hz.adm ⟨u, hu', he⟩
  have eqv : Equivalence (a.Equal q) := (a.codes b T).equiv q
  refine ⟨⟨z, hz.congr hy' ((eqFirst_equiv _ _ _).symm ⟨u, hu', he⟩)⟩, ?_⟩
  intro k
  have rot := a.eq_vadd eq' k
  rw [← hs k]
  exact ⟨fun e => eqv.trans (eqv.symm rot) (eqv.trans e eq'),
    fun e => eqv.trans rot (eqv.trans e (eqv.symm eq'))⟩

private theorem countable_orbit (x : M.OldName) : (AddAction.orbit (a.OldGroup n) x).Countable := by
  let : Countable (RestrictedRotations x.val) := restricted_countable x.val
  refine ((Set.countable_range (partners x.val)).preimage Subtype.val_injective).mono ?_
  rintro _ ⟨g, rfl⟩
  exact partners_cover x.val g.val

variable (b : Cut ↪ B) (T : Set a.K) (tests : (a.codes b T).ReplacementTests)

local notation "MarkerTest" => (fun p x =>
  F.RepresentsAt (principal p) a.input a.rank a.scope.val (M.strip a.scope) x)

/-- The old-marker names realize the larger group action at every data
condition. The new rotations act through the doubling subgroup. -/
def oldAction (step_level : m = n + 1)
    (marker_test : ∀ p x, tests.markers p x ↔ MarkerTest p x) :
    ConditionCodes.OldAction tests (a.OldGroup n) M.OldName := by
  subst m
  refine {
    name := Subtype.val
    covers := ?_
    live_vadd := fun {_ y} hx g => M.live_spin g y.property hx
    eq_vadd := ?_
    step := rotationStep h (R.core a.J) n
    range_step := rotationStep_range h (R.core a.J) n
    compat := ?_
    countable := M.countable_orbit
    bound := M.bound
    killed := rotationGroup_killed M.bounded }
  · intro p x hx hm
    obtain ⟨y, hy, he⟩ := (marker_test p x).mp hm
    have hy' := M.adm_of_old hy
    obtain ⟨z, hz⟩ := (hx p le_rfl).1
    exact ⟨⟨y, hy.1⟩, live_of_equal b hx hy' he, a.eq_of_adm hy' hz.adm he⟩
  · intro p y z hy hz he g
    obtain ⟨v, hv⟩ := (hy p le_rfl).1
    obtain ⟨w, hw⟩ := (hz p le_rfl).1
    exact a.eq_of_adm (M.adm_spin g y.property hv.adm) (M.adm_spin g z.property hw.adm)
      ((M.on_strip_eq g y.property z.property).mp ⟨p, principal_self p, a.eq_plain he⟩)
  · intro p y _ k
    exact ((a.codes b T).equiv p).refl _

/-- Only an active marker replacement needs the level comparison with
the next marker diagram. An occupied code supplies the required witness. -/
theorem even_card
    (marker_test : ∀ p x, tests.markers p x ↔ MarkerTest p x)
    (step_level : ∀ {p x}, a.Live T p x → MarkerTest p x → m = n + 1)
    {r : Code h m (system (Motion.sumProductAction B d)).Name →
        Code h m (system (Motion.sumProductAction B d)).Name → Prop}
    [IsWellOrder _ r] {p : SumData h t B} {s : Finset _}
    (E : (a.codes b T).ExactOccupancy r p s) : Even s.card := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨x, hx, _⟩ := E.occupied c hc
    obtain ⟨q, hq, hm⟩ := tests.old_markers E hx
    have level := step_level (((a.codes b T).live_mono hq hx)) ((marker_test q x).mp hm)
    exact ConditionCodes.even_card tests (M.oldAction b T tests level marker_test) E
      PartialAssignment.countably_closed
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]


end OldMarkerChart
end
end Halving.Codes.Row
