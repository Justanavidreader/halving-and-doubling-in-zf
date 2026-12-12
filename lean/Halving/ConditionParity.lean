/- Paper reference: Halving-and-doubling.latex, §6.2, Lemma 6.
Finite occupancy of orbit codes is tested on a full cone of conditions. -/

import Halving.ConditionCodes
import Halving.CopyingHits
import Halving.Orbits

/-!
# Finite orbit multiplicities at a forcing condition

The replacement tests of §6 give arbitrarily large finite families of
distinct orbits at stronger conditions. An exact finite list of occupied
codes therefore admits only moving orbits with old-marker representatives.
A common refinement of the countably many code decisions then gives the
ordinary action on an equality quotient used in the multiplicity calculation.
-/

namespace Halving.ConditionCodes

open AddAction

universe u v w c h y b
variable {P : Type u} {K : Type v} {X : Type w} {C : Type c}
  [PartialOrder P] [AddCommGroup K] [AddAction K X]

variable (A : ConditionCodes P K X C) (r : C → C → Prop)

/-- The occupied codes are already witnessed, and every later occupied
code belongs to this same finite list. -/
structure ExactOccupancy (p : P) (F : Finset C) : Prop where
  occupied : ∀ c ∈ F, A.occ r p c
  only : ∀ {q c}, q ≤ p → A.occ r q c → c ∈ F

variable {A r} in
theorem ExactOccupancy.mono {p q : P} {F : Finset C}
    (E : A.ExactOccupancy r p F) (hq : q ≤ p) : A.ExactOccupancy r q F :=
  ⟨fun c hc => A.occ_mono r hq (E.occupied c hc), fun hs => E.only (hs.trans hq)⟩

/-- Failure of the representation test persists under every refinement. -/
def Misses (test : P → X → Prop) (p : P) (x : X) : Prop :=
  ∀ q ≤ p, ¬ test q x

/-- A finite family of live names whose orbits stay distinct. -/
def Copies (p : P) (n : ℕ) : Prop :=
  ∃ q ≤ p, ∃ x : Fin n → X, (∀ i, A.live q (x i)) ∧
    ∀ s ≤ q, ∀ i j, i ≠ j → ∀ k : K, ¬ A.eq s (k +ᵥ x i) (x j)

variable [IsWellOrder C r]

/-- Decide a monotone test for countably many indices at a common refinement. -/
private theorem strengthen_countably {B : Type b} [Countable B] {p : P}
    (closed : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n)
    (test : P → B → Prop)
    (mono : ∀ {q s i}, s ≤ q → test q i → test s i)
    (dense : ∀ q ≤ p, ∀ i, ∃ s ≤ q, test s i) :
    ∃ q ≤ p, ∀ i, test q i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  have step (n : ℕ) (q : Set.Iic p) :
      ∃ s : Set.Iic p, s ≤ q ∧ ∀ i, e i = n → test s.val i := by
    by_cases hit : ∃ i, e i = n
    · obtain ⟨i, hi⟩ := hit
      obtain ⟨s, hs, ht⟩ := dense q.val q.property i
      refine ⟨⟨s, hs.trans q.property⟩, hs, fun j hj => ?_⟩
      exact he (hi.trans hj.symm) ▸ ht
    · exact ⟨q, le_rfl, fun i hi => (hit ⟨i, hi⟩).elim⟩
  choose next decreasing decides using step
  let seq : ℕ → Set.Iic p := Nat.rec ⟨p, le_rfl⟩ next
  obtain ⟨q, hq⟩ := closed (fun n => (seq n).val)
    (antitone_nat_of_succ_le fun n => decreasing n (seq n))
  exact ⟨q, hq 0, fun i => mono (hq (e i + 1)) (decides (e i) (seq (e i)) i rfl)⟩

/-- All names in a numbered finite family can be given codes at one condition. -/
private theorem code_fin {p : P} {n : ℕ} {x : Fin n → X} (hx : ∀ i, A.live p (x i)) :
    ∃ q ≤ p, ∃ c : Fin n → C, ∀ i, A.code r q (x i) (c i) := by
  classical
  induction n with
  | zero => exact ⟨p, le_rfl, Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨q, hq, c, hc⟩ := ih (x := x ∘ Fin.succ) (fun i => hx i.succ)
    obtain ⟨s, hs, d, hd⟩ := A.code_dense r (A.live_mono hq (hx 0))
    refine ⟨s, hs.trans hq, Fin.cons d c, ?_⟩
    refine Fin.cases ?_ (fun i => ?_)
    · simpa only [Fin.cons_zero] using hd
    · simpa only [Fin.cons_succ, Function.comp_apply] using A.code_mono r hs (hc i)

variable {A r} in
theorem ExactOccupancy.card_ge_of_copies {p : P} {F : Finset C} {n : ℕ}
    (E : A.ExactOccupancy r p F) (copies : A.Copies p n) : n ≤ F.card := by
  obtain ⟨q, hq, x, hx, apart⟩ := copies
  obtain ⟨s, hs, c, hc⟩ := A.code_fin r hx
  let f : Fin n → F := fun i =>
    ⟨c i, E.only (hs.trans hq) ⟨x i, A.live_mono hs (hx i), hc i⟩⟩
  have inj : Function.Injective f := by
    intro i j he
    obtain ⟨k, hk⟩ := (A.code_iff r (hc i) (hc j)).mp (congrArg Subtype.val he)
    exact not_ne_iff.mp (fun hn => apart s hs i j hn k hk)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

omit [IsWellOrder C r] in
/-- Independent copy conditions supply finite packets once their liveness
and separation tests have been transported to the original fibre. -/
theorem copies_of_independent {ι : Type*} {V : ι → Type*} {B : Type*} [Uncountable B]
    (A : ConditionCodes (PartialAssignment V) K X C)
    {root p : PartialAssignment V} {J : Set ι} {d : B → PartialAssignment V}
    (I : Copying.Independent J root d) (hp : p ≤ root) (x : B → X)
    (live : ∀ i, A.live (d i) (x i))
    (apart : ∀ {i j}, i ≠ j → ∀ q ≤ d i, q ≤ d j → ∀ k : K, ¬ A.eq q (k +ᵥ x i) (x j))
    (n : ℕ) : A.Copies p n := by
  classical
  obtain ⟨q, hq, s, hs, hit⟩ := I.extend hp n
  let e : Fin n ≃ s := (finCongr (by simpa only [Fintype.card_coe] using hs.symm)).trans
    (Fintype.equivFin s).symm
  refine ⟨q, hq, fun i => x (e i).val, fun i => A.live_mono (hit _ (e i).property) (live _), ?_⟩
  intro t ht i j hij k
  refine apart (fun he => hij (e.injective (Subtype.ext he))) t ?_ ?_ k
  · exact ht.trans (hit _ (e i).property)
  · exact ht.trans (hit _ (e j).property)

/-- The two replacement tests on a proper ideal. Marker copies keep
arbitrary stabilizers, while index copies here use fixed representatives.
The copy premises refer to the fixed stabilizer class in `A`. -/
structure ReplacementTests where
  indices : P → X → Prop
  markers : P → X → Prop
  markers_mono : ∀ {p q x}, q ≤ p → markers p x → markers q x
  proper : ∀ {p x}, A.live p x → indices p x → markers p x → False
  copy_markers : ∀ {p x}, A.live p x → Misses markers p x → ∀ n, A.Copies p n
  copy_indices : ∀ {p x}, A.live p x → Misses indices p x →
    (∀ k : K, A.eq p (k +ᵥ x) x) → ∀ n, A.Copies p n

namespace ReplacementTests

variable {A r} (T : A.ReplacementTests) {p : P} {F : Finset C} {x : X}

theorem old_markers (E : A.ExactOccupancy r p F) (hx : A.live p x) :
    ∃ q ≤ p, T.markers q x := by
  by_contra! missing
  exact Nat.not_succ_le_self _ (E.card_ge_of_copies (T.copy_markers hx missing (F.card + 1)))

include T in
theorem moves (E : A.ExactOccupancy r p F) (hx : A.live p x) :
    ∃ k : K, ¬ A.eq p (k +ᵥ x) x := by
  by_contra! fixed
  obtain ⟨q, hq, hm⟩ := T.old_markers E hx
  have missing : Misses T.indices q x := fun s hs hi =>
    T.proper (A.live_mono (hs.trans hq) hx) hi (T.markers_mono hs hm)
  exact Nat.not_succ_le_self _ ((E.mono hq).card_ge_of_copies
    (T.copy_indices (A.live_mono hq hx) missing (fun k => A.eq_mono hq (fixed k)) (F.card + 1)))

end ReplacementTests

section OldAction

variable {A} {T : A.ReplacementTests}
  {H : Type h} {Y : Type y} [AddCommGroup H] [AddAction H Y]

/-- A name type on the old marker diagrams. Its rotations preserve the
live names and their forced equality. Each name has only countably many
literal translates. -/
structure OldAction (T : A.ReplacementTests) (H : Type h) (Y : Type y)
    [AddCommGroup H] [AddAction H Y] where
  name : Y → X
  covers : ∀ {p x}, A.live p x → T.markers p x →
    ∃ y : Y, A.live p (name y) ∧ A.eq p (name y) x
  live_vadd : ∀ {p y}, A.live p (name y) → ∀ a : H, A.live p (name (a +ᵥ y))
  eq_vadd : ∀ {p y z}, A.live p (name y) → A.live p (name z) →
    A.eq p (name y) (name z) → ∀ a : H, A.eq p (name (a +ᵥ y)) (name (a +ᵥ z))
  step : K →+ H
  range_step : step.range = doubles H
  compat : ∀ {p y}, A.live p (name y) → ∀ k : K,
    A.eq p (name (step k +ᵥ y)) (k +ᵥ name y)
  countable : ∀ y : Y, (orbit H y).Countable
  bound : ℕ
  killed : ∀ a : H, (2 ^ bound : ℕ) • a = 0

private def selectedOrbits {B : Type b} (seeds : B → Y) : Set Y :=
  ⋃ i, orbit H (seeds i)

private instance {B : Type b} (seeds : B → Y) :
    AddAction H (selectedOrbits (H := H) seeds) where
  vadd g z := ⟨g +ᵥ z.val, by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp z.property
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp hi
    apply Set.mem_iUnion.mpr
    exact ⟨i, mem_orbit_iff.mpr ⟨g + a, by rw [add_vadd, ha]⟩⟩⟩
  zero_vadd z := Subtype.ext (zero_vadd H z.val)
  add_vadd g a z := Subtype.ext (add_vadd g a z.val)

@[instance_reducible] private def quotientAddAction {Z : Type b} [AddAction H Z] (S : Setoid Z)
    (preserve : ∀ (a : H) {x y}, S x y → S (a +ᵥ x) (a +ᵥ y)) :
    AddAction H (Quotient S) where
  vadd a := Quotient.map (fun z => a +ᵥ z) (fun _ _ h => preserve a h)
  zero_vadd := fun z => Quotient.inductionOn z fun x =>
    congrArg (Quotient.mk S) (zero_vadd H x)
  add_vadd a b := fun z => Quotient.inductionOn z fun x =>
    congrArg (Quotient.mk S) (add_vadd a b x)

variable {r} (T : A.ReplacementTests) (O : OldAction T H Y)

include O in
/-- At a common refinement the selected old-marker names, modulo
conditionwise equality, give an actual action and exact orbit codes. -/
theorem even_card {p : P} {F : Finset C} (E : A.ExactOccupancy r p F)
    (closed : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n) :
    Even F.card := by
  classical
  by_cases nonempty : F.Nonempty
  · choose x hx hcode using fun i : F => E.occupied i.val i.property
    obtain ⟨p₀, hp₀, markers⟩ := strengthen_countably closed (fun q (i : F) => T.markers q (x i))
      (fun h hm => T.markers_mono h hm) (fun q hq i => T.old_markers (E.mono hq) (A.live_mono hq (hx i)))
    choose seeds hseeds heq using fun i : F => O.covers (A.live_mono hp₀ (hx i)) (markers i)
    let U := selectedOrbits (H := H) seeds
    let : Countable U := (Set.countable_iUnion fun i => O.countable (seeds i)).to_subtype
    let nm (a : U) := O.name a.val
    have live (a : U) : A.live p₀ (nm a) := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp a.property
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp hi
      change A.live p₀ (O.name a.val)
      rw [← hg]
      exact O.live_vadd (hseeds i) g
    obtain ⟨q, hq, first⟩ := strengthen_countably closed
      (fun s (pair : U × U) => ∃ c, A.first r s (nm pair.1) (nm pair.2) c)
      (fun hs ⟨c, hc⟩ => ⟨c, A.first_mono r hs hc⟩)
      (fun s hs pair => A.first_dense r (A.live_mono hs (live pair.1)) (A.live_mono hs (live pair.2)))
    let S : Setoid U := ⟨fun a b => A.eq q (nm a) (nm b),
      ⟨fun _ => (A.equiv q).refl _, fun h => (A.equiv q).symm h, fun h => (A.equiv q).trans h⟩⟩
    let Z := Quotient S
    let : AddAction H Z := quotientAddAction S
      (fun g {a b} he => O.eq_vadd (A.live_mono hq (live a)) (A.live_mono hq (live b)) he g)
    let : AddAction K Z := AddAction.compHom Z O.step
    have translate (k : K) (a b : U) :
        A.eq q (nm (O.step k +ᵥ a)) (nm b) ↔ A.eq q (k +ᵥ nm a) (nm b) := by
      have he := O.compat (A.live_mono hq (live a)) k
      exact ⟨(A.equiv q).trans ((A.equiv q).symm he), (A.equiv q).trans he⟩
    let code (a b : U) : C := (first (a, b)).choose
    have code_test (a b : U) := (first (a, b)).choose_spec
    have code_eq (a b a' b' : U) : code a b = code a' b' ↔
        ∃ k : K, A.eq q (nm (O.step k +ᵥ a)) (nm a') ∧ A.eq q (nm (O.step k +ᵥ b)) (nm b') := by
      simp only [translate]
      exact A.first_iff r (code_test a b) (code_test a' b')
    let Q : OrbitCode K Z C :=
      { code := Quotient.lift₂ code (fun a b a' b' ha hb => (code_eq a b a' b').mpr
          ⟨0, by simpa only [map_zero, zero_vadd] using (show A.eq q (nm a) (nm a') from ha),
            by simpa only [map_zero, zero_vadd] using (show A.eq q (nm b) (nm b') from hb)⟩)
        exact_iff := by
          rintro ⟨a⟩ ⟨b⟩ ⟨a'⟩ ⟨b'⟩
          change code a b = code a' b' ↔ ∃ k : K,
            Quotient.mk S (O.step k +ᵥ a) = Quotient.mk S a' ∧
            Quotient.mk S (O.step k +ᵥ b) = Quotient.mk S b'
          constructor
          · intro h
            obtain ⟨k, ha, hb⟩ := (code_eq a b a' b').mp h
            exact ⟨k, Quotient.sound ha, Quotient.sound hb⟩
          · rintro ⟨k, ha, hb⟩
            exact (code_eq a b a' b').mpr ⟨k, Quotient.exact ha, Quotient.exact hb⟩ }
    have rangeQ : Set.range Q.point = (F : Set C) := by
      ext c
      constructor
      · rintro ⟨⟨a⟩, rfl⟩
        exact E.only (hq.trans hp₀) ⟨nm a, A.live_mono hq (live a), code_test a a⟩
      · intro hc
        let i : F := ⟨c, hc⟩
        let a : U := ⟨seeds i, Set.mem_iUnion.mpr ⟨i, mem_orbit_self _⟩⟩
        refine ⟨Quotient.mk S a, ?_⟩
        change code a a = c
        apply (A.code_iff r (code_test a a) (A.code_mono r (hq.trans hp₀) (hcode i))).mpr
        exact ⟨0, by simpa only [zero_vadd] using A.eq_mono hq (heq i)⟩
    have fixes (k : K) (a : U) :
        k +ᵥ (Quotient.mk S a : Z) = Quotient.mk S a ↔ A.eq q (k +ᵥ nm a) (nm a) :=
      Quotient.eq.trans (translate k a a)
    have same (a b : Z) : stabilizer K a = stabilizer K b := by
      refine Quotient.inductionOn₂ a b fun a b => ?_
      change stabilizer K (Quotient.mk S a : Z) = stabilizer K (Quotient.mk S b : Z)
      ext k
      rw [mem_stabilizer_iff, mem_stabilizer_iff, fixes, fixes]
      exact ⟨A.same_stabilizer (A.live_mono hq (live a)) (A.live_mono hq (live b)) k,
        A.same_stabilizer (A.live_mono hq (live b)) (A.live_mono hq (live a)) k⟩
    obtain ⟨c, hc⟩ := nonempty
    obtain ⟨⟨a⟩, _⟩ := (Set.ext_iff.mp rangeQ c).mpr hc
    let z : Z := Quotient.mk S a
    have moving : stabilizer K z ≠ ⊤ := by
      intro h
      obtain ⟨k, hk⟩ := T.moves (E.mono (hq.trans hp₀)) (A.live_mono hq (live a))
      have hf : k ∈ stabilizer K z := h.symm ▸ trivial
      exact hk ((fixes k a).mp (mem_stabilizer_iff.mp hf))
    have fibreQ : Q.fibre z = (F : Set C) := by
      rw [← rangeQ]
      ext c
      exact ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, same a z⟩⟩
    have finite : (Q.fibre z).Finite := fibreQ.symm ▸ F.finite_toSet
    have parity := Q.even_fibre (Function.Embedding.refl Z) O.step O.range_step
      (fun _ _ => rfl) z finite moving (fun a _ => ⟨a, rfl⟩) O.bound O.killed
    rw [fibreQ] at parity
    change Even (Nat.card F) at parity
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using parity
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

end OldAction


end Halving.ConditionCodes
