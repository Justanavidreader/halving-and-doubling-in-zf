/- Paper reference: Halving-and-doubling.latex, §1 and §6.2, Lemma 6.
The quotient by the stabilizer plus the doubles indexes the suborbits, giving parity for
finite multiplicities. -/

import Halving.OrbitsBasic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic.Abel

/-!
The splitting of a nontrivial orbit of a bounded-exponent abelian 2-group
under the subgroup of doubles. A nonzero coset induces a fixed-point-free
involution of the quotient, giving parity without counting a basis.
-/

namespace Halving

universe u v w u' v'

/-- The subgroup of all doubles in an abelian group. -/
def doubles (H : Type u) [AddCommGroup H] : AddSubgroup H :=
  ((2 : ℕ) • AddMonoidHom.id H).range

theorem mem_doubles {H : Type u} [AddCommGroup H] {a : H} :
    a ∈ doubles H ↔ ∃ b : H, (2 : ℕ) • b = a := by
  rfl

/-- If `H/D` equals its own doubles, it equals all its iterated doubles.
A bounded power of two annihilating `H` would then force `D = ⊤`. -/
theorem sup_doubles_ne_top {H : Type u} [AddCommGroup H] (D : AddSubgroup H)
    (hD : D ≠ ⊤) (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0) :
    D ⊔ doubles H ≠ ⊤ := by
  intro ht
  have step (i : ℕ) : (∀ a : H, (2 ^ i : ℕ) • a ∈ D) → ∀ a : H, a ∈ D := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      apply ih
      intro a
      have ha : a ∈ D ⊔ doubles H := ht.symm ▸ (show a ∈ (⊤ : AddSubgroup H) by trivial)
      obtain ⟨d, hd, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp ha
      obtain ⟨u, rfl⟩ := mem_doubles.mp hv
      rw [nsmul_add, ← mul_nsmul, ← pow_succ']
      exact D.add_mem (D.nsmul_mem hd _) (hi u)
  apply hD
  apply top_unique
  intro a _
  exact step n (fun x => by rw [hkill]; exact D.zero_mem) a

private theorem even_of_involution {A : Type u} (f : A → A) (hf : Function.Involutive f)
    (hn : ∀ x, f x ≠ x) : Even (Nat.card A) := by
  classical
  cases finite_or_infinite A with
  | inr hi => simp [Nat.card_eq_zero_of_infinite]
  | inl hfinit =>
    let p (x : A) := WellOrderingRel x (f x)
    let e : A ≃ A := ⟨f, f, hf, hf⟩
    have he : ∀ x, p x ↔ ¬p (e x) := by
      intro x
      change WellOrderingRel x (f x) ↔ ¬ WellOrderingRel (f x) (f (f x))
      rw [hf x]
      refine ⟨fun h h' => (asymm h h'), ?_⟩
      intro h
      exact (trichotomous_of WellOrderingRel x (f x)).resolve_right
        (not_or.mpr ⟨Ne.symm (hn x), h⟩)
    have h := (Nat.card_congr (Equiv.sumCompl p)).symm
    rw [Nat.card_sum, Nat.card_congr (e.subtypeEquiv (q := fun x => ¬p x) he)] at h
    exact ⟨_, h⟩

/-- Finite indices `[H : D + 2H]` are even when the old orbit `H/D` moves.
As usual an infinite index has natural value zero. -/
theorem even_index_sup_doubles {H : Type u} [AddCommGroup H] (D : AddSubgroup H)
    (hD : D ≠ ⊤) (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0) :
    Even (D ⊔ doubles H).index := by
  let P := D ⊔ doubles H
  obtain ⟨g, hg⟩ : ∃ g : H, g ∉ P := by
    by_contra! h
    exact sup_doubles_ne_top D hD n hkill (top_unique (fun a _ => h a))
  let z : H ⧸ P := g
  have hz : z ≠ 0 := fun h => hg ((QuotientAddGroup.eq_zero_iff g).mp h)
  have hzz : z + z = 0 := by
    rw [show z = (g : H ⧸ P) from rfl, ← QuotientAddGroup.mk_add,
      QuotientAddGroup.eq_zero_iff]
    exact (show doubles H ≤ P from le_sup_right) (mem_doubles.mpr ⟨g, two_nsmul g⟩)
  rw [AddSubgroup.index_eq_card]
  refine even_of_involution (fun a : H ⧸ P => z + a) (fun a => ?_) (fun a ha => ?_)
  · change z + (z + a) = a
    rw [← add_assoc, hzz, zero_add]
  · exact hz (add_right_cancel (ha.trans (zero_add a).symm))

/-- Two surjections with identical equality tests have equivalent targets. -/
private theorem compare_surjections {A : Type u} {B : Type v} {D : Type w}
    (f : A → B) (g : A → D) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ a b, f a = f b ↔ g a = g b) : Nonempty (B ≃ D) := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  refine ⟨Equiv.ofBijective (fun b => g (s b)) ⟨?_, ?_⟩⟩
  · intro b b' h
    exact (hs b).symm.trans (((he _ _).mpr h).trans (hs b'))
  · intro d
    obtain ⟨a, rfl⟩ := hg d
    exact ⟨f a, (he _ _).mp (hs _)⟩

namespace OrbitCode

open AddAction

variable {K : Type u} {X : Type v} {C : Type w} [AddCommGroup K] [AddAction K X]
    {H : Type u'} {Y : Type v'} [AddCommGroup H] [AddAction H Y]
    (c : OrbitCode K X C) (ι : Y ↪ X) (φ : K →+ H)
    (range_eq : φ.range = doubles H) (compat : ∀ (k : K) (y : Y), ι (φ k +ᵥ y) = k +ᵥ ι y)

/-- Point-orbit codes inside one orbit of the larger group on the old part. -/
def splitCodes (y : Y) : Set C := Set.range (fun a : H => c.point (ι (a +ᵥ y)))

include range_eq compat in
theorem translate_iff (y : Y) (a b : H) :
    c.point (ι (a +ᵥ y)) = c.point (ι (b +ᵥ y)) ↔
      -a + b ∈ stabilizer H y ⊔ doubles H := by
  rw [c.point_eq_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨k, hk⟩
    rw [← compat, ι.injective.eq_iff, vadd_vadd] at hk
    refine ⟨-(φ k + a) + b, ?_, φ k, ?_, by abel⟩
    · rw [mem_stabilizer_iff, add_vadd, ← hk, neg_vadd_vadd]
    · rw [← range_eq]
      exact ⟨k, rfl⟩
  · rintro ⟨d, hd, v, hv, hdv⟩
    rw [← range_eq, AddMonoidHom.mem_range] at hv
    obtain ⟨k, rfl⟩ := hv
    have hb : b = φ k + (a + d) := by
      calc
        b = a + (-a + b) := by abel
        _ = a + (d + φ k) := by rw [hdv]
        _ = _ := by abel
    refine ⟨k, ?_⟩
    rw [← compat, hb, add_vadd, add_vadd, mem_stabilizer_iff.mp hd]

include range_eq compat in
/-- The precise index formula, including the infinite case as an equivalence. -/
theorem split_equiv (y : Y) :
    Nonempty ((c.splitCodes (H := H) ι y) ≃ (H ⧸ (stabilizer H y ⊔ doubles H))) := by
  let f := fun a : H => c.point (ι (a +ᵥ y))
  change Nonempty ((Set.range f) ≃ (H ⧸ (stabilizer H y ⊔ doubles H)))
  refine compare_surjections (Set.rangeFactorization f) QuotientAddGroup.mk
    Set.rangeFactorization_surjective QuotientAddGroup.mk_surjective ?_
  intro a b
  rw [Subtype.ext_iff, QuotientAddGroup.eq]
  exact c.translate_iff ι φ range_eq compat y a b

include range_eq compat in
theorem split_even (y : Y) (hy : stabilizer H y ≠ ⊤)
    (n : ℕ) (hkill : ∀ a : H, (2 ^ n : ℕ) • a = 0) :
    Even (Nat.card (c.splitCodes (H := H) ι y)) := by
  obtain ⟨e⟩ := c.split_equiv ι φ range_eq compat y
  rw [Nat.card_congr e, ← AddSubgroup.index_eq_card]
  exact even_index_sup_doubles _ hy n hkill

end OrbitCode
end Halving
