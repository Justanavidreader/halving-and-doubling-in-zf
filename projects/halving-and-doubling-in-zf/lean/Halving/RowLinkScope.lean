/- Paper reference: Halving-and-doubling.latex, §§5.2 and 7.
Changing the diagram at which a stable point is read preserves its codes. -/

import Halving.RowLink
import Halving.CodesRow
import Halving.ConditionAssemblyRepresentatives

open OAI.PartitionConsistency.ForcingQuotient OAI.PartitionConsistency.SetForcingNames
open Halving.Support Halving.Locality Halving.Locality.Geometry Halving.Cycles

namespace Halving.Codes.Row

noncomputable section

universe u

variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  (a : Row F R m)

local notation "Nm" => SymmetricSystem.Name (system (Motion.sumProductAction B d))

/-- Read the same row at a different diagram in the cone. -/
def atScope (s : Set.Iic base) (low : R.low m s) : Row F R m :=
  {a with scope := s, low := low}

private theorem related_of_reps {p : SumData h t B} {r s : Set.Iic base} {x y : Nm}
    {X : (a.names p).system.CanonicalFibre a.J}
    (hx : (a.names p).Represents r x X) (hy : (a.names p).Represents s y X) :
    F.RelatedAt a.input a.rank p r s x y := by
  apply RelatedAt.of_same a.local_input a.cone
    (hx := F.atData_of_principal hx.adm) (hy := F.atData_of_principal hy.adm)
  have h := X.property.2 r hx.mem s hy.mem
  rw [← hx.at_pos hx.mem hx.adm, ← hy.at_pos hy.mem hy.adm] at h
  exact h

private theorem represents_of_related {p : SumData h t B} {r s : Set.Iic base} {x y : Nm}
    {X : (a.names p).system.CanonicalFibre a.J} (hs : s ∈ a.J)
    (hx : (a.names p).Represents r x X) (hy : (a.names p).adm s y)
    (rel : F.RelatedAt a.input a.rank p r s x y) :
    (a.names p).Represents s y X := by
  have h : (a.names p).system.Same ((a.names p).name x hx.adm) ((a.names p).name y hy) :=
    RelatedAt.same a.local_input a.cone rel (F.atData_of_principal hx.adm) (F.atData_of_principal hy)
  rw [hx.at_pos hx.mem hx.adm] at h
  exact ⟨hs, hy, (h.symm.trans (X.property.2 r hx.mem s hs)).eq⟩

private theorem equal_iff_same_fibre {p : SumData h t B} {x y : Nm}
    {X Y : (a.names p).system.CanonicalFibre a.J}
    (hx : (a.names p).Represents a.scope x X) (hy : (a.names p).Represents a.scope y Y) :
    a.Equal p x y ↔ X = Y := by
  constructor
  · intro eq
    have he : (a.names p).eq a.scope x y := ⟨p, principal_self p, a.eq_plain eq⟩
    exact hx.unique (hy.congr hx.adm (((a.names p).equiv _).symm he))
  · rintro rfl
    exact a.eq_of_adm hx.adm hy.adm (hx.eq hy)

private theorem spin_rep {p : SumData h t B} {r : Set.Iic base} {x : Nm}
    {X : (a.names p).system.CanonicalFibre a.J} (low : R.low m r) (k : a.K)
    (hx : (a.names p).Represents r x X) :
    (a.names p).Represents r (k +ᵥ x)
      ((a.facts p).invisible.rotated (a.ref.base a.place) k.val (R.sub (a.ref.base a.place) k.property) X) :=
  (a.facts p).invisible.rotated_rep (a.ref.base a.place) low k.val (R.sub (a.ref.base a.place) k.property) hx

private theorem shift_scope_iff {p : SumData h t B} {s : Set.Iic base} (low : R.low m s)
    {x y x' y' : Nm} {X Y : (a.names p).system.CanonicalFibre a.J}
    (hx : (a.names p).Represents a.scope x X) (hx' : (a.names p).Represents s x' X)
    (hy : (a.names p).Represents a.scope y Y) (hy' : (a.names p).Represents s y' Y)
    (k : a.K) :
    a.Equal p (k +ᵥ x) y ↔ (a.atScope s low).Equal p (k +ᵥ x') y' := by
  exact (a.equal_iff_same_fibre (a.spin_rep a.low k hx) hy).trans
    ((a.atScope s low).equal_iff_same_fibre (a.spin_rep low k hx') hy').symm

private theorem live_atScope {H : Set a.K} {p : SumData h t B} {s : Set.Iic base} {x : Nm}
    (hs : s ∈ a.J) (low : R.low m s) (hx : a.Live H p x) :
    ∃ y, (a.atScope s low).Live H p y ∧ F.RelatedAt a.input a.rank p a.scope s x y := by
  obtain ⟨reps, hReps⟩ := a.uniform hx
  let y := reps ⟨s, hs⟩
  obtain ⟨X, hX, hAt⟩ := hReps p le_rfl
  refine ⟨y, ?_, a.related_of_reps hX (hAt ⟨s, hs⟩)⟩
  intro q hq
  obtain ⟨Y, hY, hAt⟩ := hReps q hq
  have hY' := hAt ⟨s, hs⟩
  exact ⟨⟨Y, hY'⟩, fun k => (a.shift_scope_iff low hY hY' hY hY' k).symm.trans ((hx q hq).2 k)⟩

/-- A certificate can be read using different representatives at another position.
Its recorded lists of names on the placed chain already witness the new reading. -/
private theorem describes_atScope (b : Cut ↪ B) {H : Set a.K} {p : SumData h t B}
    {s : Set.Iic base} (hs : s ∈ a.J) (low : R.low m s) {x y x' y' : Nm} {z : Code h m Nm}
    (hx : a.Live H p x) (hy : a.Live H p y)
    (hx' : (a.atScope s low).Live H p x') (hy' : (a.atScope s low).Live H p y')
    (ex : F.RelatedAt a.input a.rank p a.scope s x x')
    (ey : F.RelatedAt a.input a.rank p a.scope s y y')
    (hc : (a.codes b H).describes p x y z) :
    ((a.atScope s low).codes b H).describes p x' y' z := by
  obtain ⟨u, v, ⟨place, σ, τ, cert, reads⟩, k, eu, ev⟩ := hc
  let A := (a.atScope s low).codes b H
  refine ⟨k +ᵥ x', k +ᵥ y', ⟨place, σ, τ, cert, ?_⟩, k, (A.equiv p).refl _, (A.equiv p).refl _⟩
  intro q hq
  obtain ⟨X, Y, hX, hY, hLists⟩ := reads q hq
  have transfer {x x' u : Nm} {X : (a.names q).system.CanonicalFibre a.J}
      (hx : a.Live H p x) (hx' : (a.atScope s low).Live H p x')
      (ex : F.RelatedAt a.input a.rank p a.scope s x x')
      (eu : a.Equal p (k +ᵥ x) u) (hu : (a.names q).Represents a.scope u X) :
      (a.names q).Represents s (k +ᵥ x') X := by
    obtain ⟨Z, hZ⟩ := (hx q hq).1
    obtain ⟨Z', hZ'⟩ := (hx' q hq).1
    have same := a.represents_of_related hs hZ hZ'.adm (ex.mono_data hq)
    have e := (a.equal_iff_same_fibre (a.spin_rep a.low k hZ) hu).mp ((a.codes b H).eq_mono hq eu)
    exact e ▸ a.spin_rep low k same
  exact ⟨X, Y, transfer hx hx' ex eu hX, transfer hy hy' ey ev hY, hLists⟩

/-- On a stable ideal, changing the scope preserves orbit and code tests
under the canonical identification of its live representatives. -/
def linkScope (b : Cut ↪ B) (H : Set a.K) (ha : a.scope ∈ a.J)
    {s : Set.Iic base} (hs : s ∈ a.J) (low : R.low m s) :
    ConditionCodes.Link (a.codes b H) ((a.atScope s low).codes b H) (OrderIso.refl _) where
  rotation := AddEquiv.refl _
  rel p x y := a.Live H p x ∧ (a.atScope s low).Live H p y ∧ F.RelatedAt a.input a.rank p a.scope s x y
  mono := fun hq ⟨hx, hy, h⟩ =>
    ⟨(a.codes b H).live_mono hq hx, ((a.atScope s low).codes b H).live_mono hq hy, h.mono_data hq⟩
  lives := fun ⟨hx, hy, _⟩ => ⟨hx, hy⟩
  forth := by
    intro p x hx
    obtain ⟨y, hy, h⟩ := a.live_atScope hs low hx
    exact ⟨y, hx, hy, h⟩
  back := by
    intro p y hy
    obtain ⟨x, hx, h⟩ := (a.atScope s low).live_atScope ha a.low hy
    exact ⟨x, hx, hy, h.symm⟩
  shift_iff := by
    intro p x y x' y' ⟨hx, hx', ex⟩ ⟨hy, hy', ey⟩ k
    obtain ⟨X, hX⟩ := (hx p le_rfl).1
    obtain ⟨Y, hY⟩ := (hy p le_rfl).1
    obtain ⟨_, hX'⟩ := (hx' p le_rfl).1
    obtain ⟨_, hY'⟩ := (hy' p le_rfl).1
    exact a.shift_scope_iff low hX (a.represents_of_related hs hX hX'.adm ex)
      hY (a.represents_of_related hs hY hY'.adm ey) k
  describes_iff := by
    intro p x y x' y' z ⟨hx, hx', ex⟩ ⟨hy, hy', ey⟩
    exact ⟨a.describes_atScope b hs low hx hy hx' hy' ex ey,
      (a.atScope s low).describes_atScope b ha a.low hx' hy' hx hy ex.symm ey.symm⟩

end
end Halving.Codes.Row
