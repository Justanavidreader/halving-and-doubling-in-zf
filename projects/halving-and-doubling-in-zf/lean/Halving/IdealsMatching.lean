/- Paper reference: Halving-and-doubling.latex, §7.
Fibrewise oriented matchings evaluate to a matching on a directed cover. -/

import Halving.Ideals
import Halving.Matching

/-!
# Matching the represented elements

One oriented matching on each canonical fibre gives compatible local graphs.
The union of their evaluations is a matching whenever the conditions used for
evaluation are directed toward stronger conditions and cover the actual set.
This last step does not require any additional choice of representatives.
-/

namespace Halving.LocalSystem

universe u v w

variable {D : Type u} [PartialOrder D] {X : D → Type v} (F : LocalSystem D X)
variable {I : Set D} {r s : D}

/-- A table of graphs on the common fibres. -/
abbrev Table := ∀ I : Set D, F.CanonicalFibre I → F.CanonicalFibre I → Prop

variable (R : F.Table)

/-- Pull the graph back to the local set, joining only points of the same ideal. -/
def assembled (r : D) (x y : X r) : Prop :=
  ∃ I : Set D, ∃ (hr : r ∈ I) (hx : F.ideal r x = I) (hy : F.ideal r y = I),
    R I (F.toCanonical hr ⟨x, hx⟩) (F.toCanonical hr ⟨y, hy⟩)

theorem assembled_ideal {x y : X r} (h : F.assembled R r x y) :
    F.ideal r x = F.ideal r y := by
  obtain ⟨_, _, hx, hy, _⟩ := h
  exact hx.trans hy.symm

theorem assembled_iff (hr : r ∈ I) (x y : F.Fibre I r) :
    F.assembled R r x.val y.val ↔ R I (F.toCanonical hr x) (F.toCanonical hr y) := by
  constructor
  · rintro ⟨J, _, hx, _, h⟩
    have e : J = I := hx.symm.trans x.property
    subst e
    exact h
  · exact fun h => ⟨I, hr, x.property, y.property, h⟩

theorem assembled_matching (valid : ∀ I, IsOrientedMatching (R I)) (r : D) :
    IsOrientedMatching (F.assembled R r) := by
  constructor
  · intro x y hxy hyx
    obtain ⟨I, hr, hx, hy, h⟩ := hxy
    exact (valid I).asymm h ((F.assembled_iff R hr ⟨y, hy⟩ ⟨x, hx⟩).mp hyx)
  · intro x
    let I := F.ideal r x
    have hr : r ∈ I := F.self_mem x
    let x' : F.Fibre I r := ⟨x, rfl⟩
    have matchOn := (valid I).pullback (F.toCanonical hr)
    obtain ⟨y, hy, unique⟩ := matchOn.unique x'
    refine ⟨y.val, (or_congr (F.assembled_iff R hr x' y) (F.assembled_iff R hr y x')).mpr hy,
      ?_⟩
    intro z hz
    have e : F.ideal r z = I := hz.elim
      (fun h => (F.assembled_ideal R h).symm) (fun h => F.assembled_ideal R h)
    let z' : F.Fibre I r := ⟨z, e⟩
    have h := (or_congr (F.assembled_iff R hr x' z') (F.assembled_iff R hr z' x')).mp hz
    exact congrArg Subtype.val (unique z' h)

theorem assembled_transport (hr : r ∈ I) (hs : s ∈ I) (x y : F.Fibre I r) :
    F.assembled R s (F.transport hr hs x).val (F.transport hr hs y).val ↔
      F.assembled R r x.val y.val := by
  rw [F.assembled_iff R hs, F.assembled_iff R hr, F.toCanonical_transport,
    F.toCanonical_transport]

/-- Both partners and the order of the edge agree after strengthening. -/
theorem assembled_incl (a : r ≤ s) (x y : X s) :
    F.assembled R r (F.incl a x) (F.incl a y) ↔ F.assembled R s x y := by
  by_cases eq : F.ideal s x = F.ideal s y
  · have hs := F.self_mem x
    have hr := F.ideal_lower x a hs
    have h := F.assembled_transport R hs hr ⟨x, rfl⟩ ⟨y, eq.symm⟩
    rw [F.transport_incl hr hs a, F.transport_incl hr hs a] at h
    exact h
  · constructor
    · intro h
      have e := F.assembled_ideal R h
      rw [F.ideal_incl, F.ideal_incl] at e
      exact (eq e).elim
    · exact fun h => (eq (F.assembled_ideal R h)).elim

/-- Evaluation over a directed family of actual conditions. The values may live
in a different universe from the local representations. -/
structure Evaluation (G : Set D) (A : Type w) where
  directed : DirectedOn (· ≥ ·) G
  eval : ∀ r, r ∈ G → X r → A
  injective : ∀ r hr, Function.Injective (eval r hr)
  coherent : ∀ {r s} (hr : r ∈ G) (hs : s ∈ G) (a : r ≤ s) (x : X s),
    eval r hr (F.incl a x) = eval s hs x
  cover : ∀ x : A, ∃ r, ∃ hr : r ∈ G, ∃ y : X r, eval r hr y = x

namespace Evaluation

variable {F} {G : Set D} {A : Type w} (E : F.Evaluation G A)
variable (M : ∀ r, X r → X r → Prop)

/-- The graph obtained by evaluating all the local edges. -/
def edge (x y : A) : Prop :=
  ∃ r, ∃ hr : r ∈ G, ∃ u v : X r,
    E.eval r hr u = x ∧ E.eval r hr v = y ∧ M r u v

/-- An incident edge, with its direction left open, has a local witness. -/
theorem incident {x y : A} (h : E.edge M x y ∨ E.edge M y x) :
    ∃ r, ∃ hr : r ∈ G, ∃ u v : X r, E.eval r hr u = x ∧ E.eval r hr v = y ∧
      (M r u v ∨ M r v u) := by
  rcases h with ⟨r, hr, u, v, e, f, h⟩ | ⟨r, hr, v, u, f, e, h⟩
  · exact ⟨r, hr, u, v, e, f, Or.inl h⟩
  · exact ⟨r, hr, u, v, e, f, Or.inr h⟩

/-- Local matchings glue by taking a common strengthening of two witnesses.
It suffices that every local edge survives strengthening. -/
theorem edge_matching (valid : ∀ r, IsOrientedMatching (M r))
    (mono : ∀ {r s} (a : r ≤ s) (x y : X s), M s x y → M r (F.incl a x) (F.incl a y)) :
    IsOrientedMatching (E.edge M) := by
  constructor
  · rintro x y ⟨r, hr, u, v, ex, ey, h⟩ ⟨s, hs, w, z, fy, fx, k⟩
    obtain ⟨t, ht, a, b⟩ := E.directed r hr s hs
    have ux : F.incl b z = F.incl a u :=
      E.injective t ht (by rw [E.coherent ht hs b, E.coherent ht hr a, ex, fx])
    have vy : F.incl b w = F.incl a v :=
      E.injective t ht (by rw [E.coherent ht hs b, E.coherent ht hr a, ey, fy])
    have k' := mono b w z k
    rw [ux, vy] at k'
    exact (valid t).asymm (mono a u v h) k'
  · intro x
    obtain ⟨r, hr, u, ex⟩ := E.cover x
    obtain ⟨v, hv, _⟩ := (valid r).unique u
    refine ⟨E.eval r hr v, ?_, ?_⟩
    · exact hv.elim (fun h => Or.inl ⟨r, hr, u, v, ex, rfl, h⟩)
        (fun h => Or.inr ⟨r, hr, v, u, rfl, ex, h⟩)
    · intro y hy
      obtain ⟨s, hs, w, z, fx, fy, k⟩ := E.incident M hy
      obtain ⟨t, ht, a, b⟩ := E.directed r hr s hs
      have ux : F.incl b w = F.incl a u :=
        E.injective t ht (by rw [E.coherent ht hs b, E.coherent ht hr a, ex, fx])
      have h' := hv.imp (mono a u v) (mono a v u)
      have k' := k.imp (mono b w z) (mono b z w)
      rw [ux] at k'
      have e := ((valid t).unique (F.incl a u)).unique k' h'
      rw [← fy, ← E.coherent ht hs b, ← E.coherent ht hr a, e]

/-- The assembly step for a table of canonical fibre matchings. -/
theorem assembled_matching (R : F.Table) (valid : ∀ I, IsOrientedMatching (R I)) :
    IsOrientedMatching (E.edge (F.assembled R)) :=
  E.edge_matching _ (F.assembled_matching R valid)
    (fun a x y => (F.assembled_incl R a x y).mpr)

end Evaluation
end Halving.LocalSystem
