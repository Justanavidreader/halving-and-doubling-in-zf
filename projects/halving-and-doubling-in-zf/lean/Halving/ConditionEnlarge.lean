/- Paper reference: Halving-and-doubling.latex, §§6.1 and 6.3.
A persistent failure of one replacement yields as many distinct named
members as requested. Thus the next base may be chosen without any
external generic or simultaneous enumeration. -/

import Halving.CopyCertCore
import Halving.ConditionRich

open Halving.Support Halving.Locality Halving.Locality.Geometry

namespace Halving.Codes.Row.ReplacementGeometry
noncomputable section

universe u v w
variable {I S B D G : Type u} {h : I → ℕ} {t : S → ℕ}
  [PartialOrder D] [Group G] {L : Set I} {m : ℕ} {base : D}
  {d : Motion h t →* (D ≃o D)}
  {F : Geometry (system (Motion.sumProductAction B d)) (I ⊕ S)}
  {R : Layout h t L G (Set.Iic base)}
  {a : Row F R m} {A₀ : Type v} {A₁ : Type w} [Uncountable A₀] [Uncountable A₁]
  (C : ReplacementGeometry a A₀ A₁)
  {x : (system (Motion.sumProductAction B d)).Name} {p : SumData h t B}

private theorem rich_on_side {A : Type*} [Uncountable A] {root : D}
    (side : CopySide a A root) (hrank : a.rank = nameRank a.input.raw)
    (hx : F.AtData a.input a.rank p a.scope.val x)
    (he : F.Equivariant) (hs : ∀ g r, d (Motion.spin t g) r = r)
    (miss : ∀ e ≤ p, ¬ a.ReplacementAt root e x) :
    F.Rich a.input p a.scope.val := by
  intro q hq n
  obtain ⟨s,hq',f,adm,dist⟩ := side.finite_names he hs (F.atData_mono hq hx)
    (fun e le => miss e (le.trans hq)) n
  refine ⟨s,hq',f,?_,?_⟩
  · rw [← hrank]; exact adm
  · intro i j e hel eq
    by_contra hne
    exact dist e hel i j hne eq

include C in
/-- If the ideal is proper, choose the copied coordinate after strengthening.
No claim about preserving stabilizers is needed here. -/
theorem rich_below (hrank : a.rank = nameRank a.input.raw)
    (hx : F.StableAt a.input a.rank a.J p a.scope x) :
    ∃ q ≤ p, F.Rich a.input q a.scope.val := by
  by_cases old : ∃ q ≤ p, a.ReplacementAt C.indicesRoot q x
  · obtain ⟨q,hq,hit⟩ := old
    refine ⟨q,hq,rich_on_side C.markers hrank (F.atData_mono hq hx.1) C.equivariant C.spin ?_⟩
    intro r hr h
    obtain ⟨y,hy,he⟩ := F.representsAt_meet C.meets C.indices.source_root
      C.markers.source_root C.local_old (F.representsAt_mono_data hr hit) h
    apply C.proper
    rw [← hx.2 r (hr.trans hq)]
    exact ⟨⊤,le_top,le_rfl,y,F.atData_incl C.base_le (atData_of_principal hy),
      eqF_of_principal he⟩
  · exact ⟨p,le_rfl,rich_on_side C.indices hrank hx.1 C.equivariant C.spin
      (fun q hq h => old ⟨q,hq,h⟩)⟩

end
end Halving.Codes.Row.ReplacementGeometry
