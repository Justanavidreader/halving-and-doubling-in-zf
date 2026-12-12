/- Paper reference: Halving-and-doubling.latex, §7.
Relabelled conditions and name codes induce canonical fibre equivalences. -/

import Halving.IdealsEvaluation

/-!
# Covariance of the assembled name test

Both the conditions and the name codes can be relabelled. An identification of
the two name presentations induces a canonical equivalence on the common fibres,
without choosing base positions compatibly with the relabelling.
-/

namespace Halving.LocalNames

universe u v i j

variable {D : Type u} [PartialOrder D] {N : Type v}
    {E : Type i} [PartialOrder E] {M : Type j}

/-- Relabelling the names and the diagram positions preserves the two local tables. -/
structure Transport (A : LocalNames D N) (B : LocalNames E M) where
  diag : D ≃o E
  name : N ≃ M
  adm_iff : ∀ r x, A.adm r x ↔ B.adm (diag r) (name x)
  eq_iff : ∀ r x y, A.eq r x y ↔ B.eq (diag r) (name x) (name y)

namespace Transport

variable {A : LocalNames D N} {B : LocalNames E M} (T : Transport A B)
  {r s : D} {I : Set D}

/-- Apply the relabelling to a quotient representative. -/
def map (r : D) : A.Rep r → B.Rep (T.diag r) :=
  Quotient.lift (fun x => B.name (T.name x.val) ((T.adm_iff r x.val).mp x.property))
    (fun u v h => (B.name_eq _ _).mpr ((T.eq_iff r u.val v.val).mp h))

theorem map_bijective (r : D) : Function.Bijective (T.map r) := by
  constructor
  · intro x y
    obtain ⟨u, hu, rfl⟩ := A.exists_name x
    obtain ⟨v, hv, rfl⟩ := A.exists_name y
    intro h
    exact (A.name_eq hu hv).mpr ((T.eq_iff r u v).mpr
      ((B.name_eq ((T.adm_iff _ _).mp hu) ((T.adm_iff _ _).mp hv)).mp h))
  · intro y
    obtain ⟨v, hv, rfl⟩ := B.exists_name y
    obtain ⟨u, rfl⟩ := T.name.surjective v
    exact ⟨A.name u ((T.adm_iff r _).mpr hv), rfl⟩

noncomputable def rep (r : D) : A.Rep r ≃ B.Rep (T.diag r) :=
  Equiv.ofBijective (T.map r) (T.map_bijective r)

@[simp] theorem rep_name (x : N) (hx : A.adm r x) :
    T.rep r (A.name x hx) = B.name (T.name x) ((T.adm_iff r x).mp hx) := rfl

@[simp] theorem rep_incl (a : r ≤ s) (x : A.Rep s) :
    T.rep r (A.system.incl a x) = B.system.incl (T.diag.monotone a) (T.rep s x) := by
  obtain ⟨u, hu, rfl⟩ := A.exists_name x
  rfl

theorem same_iff (x : A.Rep r) (y : A.Rep s) :
    A.system.Same x y ↔ B.system.Same (T.rep r x) (T.rep s y) := by
  constructor
  · rintro ⟨t, a, b, z, rfl, rfl⟩
    exact ⟨_, _, _, T.rep t z, (T.rep_incl a z).symm, (T.rep_incl b z).symm⟩
  · rintro ⟨u, a, b, w, e, f⟩
    obtain ⟨t, rfl⟩ := T.diag.surjective u
    obtain ⟨z, rfl⟩ := (T.rep t).surjective w
    refine ⟨t, T.diag.le_iff_le.mp a, T.diag.le_iff_le.mp b, z,
      (T.rep r).injective ?_, (T.rep s).injective ?_⟩
    · rw [T.rep_incl]
      exact e
    · rw [T.rep_incl]
      exact f

theorem ideal_rep (x : A.Rep r) :
    B.system.ideal (T.diag r) (T.rep r x) = T.diag '' A.system.ideal r x := by
  ext u
  obtain ⟨s, rfl⟩ := T.diag.surjective u
  have image (P : Set D) : T.diag s ∈ T.diag '' P ↔ s ∈ P := by
    constructor
    · rintro ⟨u, hu, e⟩
      exact T.diag.injective e ▸ hu
    · exact Set.mem_image_of_mem _
  rw [image, B.system.mem_ideal_iff,
    A.system.mem_ideal_iff]
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨v, rfl⟩ := (T.rep s).surjective y
    exact ⟨v, (T.same_iff x v).mpr h⟩
  · rintro ⟨y, h⟩
    exact ⟨_, (T.same_iff x y).mp h⟩

noncomputable def fibre (I : Set D) (r : D) :
    A.system.Fibre I r ≃ B.system.Fibre (T.diag '' I) (T.diag r) :=
  (T.rep r).subtypeEquiv (fun x => by
    rw [T.ideal_rep, Set.image_eq_image T.diag.injective])

@[simp] theorem fibre_val (x : A.system.Fibre I r) :
    (T.fibre I r x).val = T.rep r x.val := rfl

private noncomputable def lift (p : A.system.CanonicalFibre I) :
    B.system.CanonicalFibre (T.diag '' I) :=
  let r := p.property.1.choose
  let hr : r ∈ I := p.property.1.choose_spec
  B.system.toCanonical (Set.mem_image_of_mem T.diag hr) (T.fibre I r (p.val r hr))

private theorem lift_at (hr : r ∈ I) (p : A.system.CanonicalFibre I) :
    T.lift p =
      B.system.toCanonical (Set.mem_image_of_mem T.diag hr) (T.fibre I r (p.val r hr)) := by
  apply (B.system.toCanonical_eq_iff _ _ _ _).mpr
  exact (T.same_iff _ _).mp (p.property.2 _ _ r hr)

private theorem lift_bijective (I : Set D) : Function.Bijective (T.lift (I := I)) := by
  constructor
  · intro x y h
    obtain ⟨r, hr⟩ := x.property.1
    rw [T.lift_at hr x, T.lift_at hr y] at h
    apply (A.system.toCanonical hr).symm.injective
    exact (T.fibre _ _).injective ((B.system.toCanonical _).injective h)
  · intro y
    obtain ⟨r, hr⟩ := y.property.1.of_image
    let e := (T.fibre I r).trans (B.system.toCanonical (Set.mem_image_of_mem T.diag hr))
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨A.system.toCanonical hr x, ?_⟩
    rw [T.lift_at hr]
    change e (A.system.transport hr hr x) = e x
    rw [A.system.transport_refl]

/-- Transport of canonical fibres. -/
noncomputable def canonical (I : Set D) :
    A.system.CanonicalFibre I ≃ B.system.CanonicalFibre (T.diag '' I) :=
  Equiv.ofBijective _ (T.lift_bijective I)

theorem canonical_at (hr : r ∈ I) (p : A.system.CanonicalFibre I) :
    T.canonical I p =
      B.system.toCanonical (Set.mem_image_of_mem T.diag hr) (T.fibre I r (p.val r hr)) :=
  T.lift_at hr p

@[simp] theorem canonical_local (hr : r ∈ I) (x : A.system.Fibre I r) :
    T.canonical I (A.system.toCanonical hr x) =
      B.system.toCanonical (Set.mem_image_of_mem T.diag hr) (T.fibre I r x) := by
  rw [T.canonical_at hr]
  change B.system.toCanonical _ (T.fibre I r (A.system.transport hr hr x)) = _
  rw [A.system.transport_refl]

variable (R : A.system.Table) (S : B.system.Table)
  (cov : ∀ I x y, R I x y ↔ S (T.diag '' I) (T.canonical I x) (T.canonical I y))

include cov

theorem assembled_iff (r : D) (x y : A.Rep r) :
    A.system.assembled R r x y ↔ B.system.assembled S (T.diag r) (T.rep r x) (T.rep r y) := by
  by_cases h : A.system.ideal r x = A.system.ideal r y
  · let I := A.system.ideal r x
    have hr : r ∈ I := A.system.self_mem x
    let x' : A.system.Fibre I r := ⟨x, rfl⟩
    let y' : A.system.Fibre I r := ⟨y, h.symm⟩
    have e := cov I (A.system.toCanonical hr x') (A.system.toCanonical hr y')
    rw [T.canonical_local, T.canonical_local] at e
    exact (A.system.assembled_iff R hr x' y').trans
      (e.trans (B.system.assembled_iff S (Set.mem_image_of_mem T.diag hr) _ _).symm)
  · constructor
    · exact fun m => (h (A.system.assembled_ideal R m)).elim
    · intro m
      have e := B.system.assembled_ideal S m
      rw [T.ideal_rep, T.ideal_rep, Set.image_eq_image T.diag.injective] at e
      exact (h e).elim

/-- Covariance of the test on the original name codes. -/
theorem test_iff (r : D) (x y : N) :
    A.test R r x y ↔ B.test S (T.diag r) (T.name x) (T.name y) := by
  constructor
  · rintro ⟨hx, hy, m⟩
    exact ⟨(T.adm_iff _ _).mp hx, (T.adm_iff _ _).mp hy,
      (T.assembled_iff R S cov r _ _).mp m⟩
  · rintro ⟨hx, hy, m⟩
    have u := (T.adm_iff r x).mpr hx
    have v := (T.adm_iff r y).mpr hy
    exact ⟨u, v, (T.assembled_iff R S cov r (A.name x u) (A.name y v)).mpr m⟩

end Transport
end Halving.LocalNames
