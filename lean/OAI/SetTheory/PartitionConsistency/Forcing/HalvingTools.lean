import OAI.SetTheory.PartitionConsistency.Forcing.EquivariantMixing

/- Adapted from OpenAI math, Apache-2.0 (see lean/OAI/LICENSE).
   General lemmas selected from ProductNames.lean and OrbitNames.lean.
   Product-specific sections and their imports have been removed. -/

namespace OAI

/-! ## ProductSystem -/

namespace PartitionConsistency.SetForcingNames
universe u v
noncomputable section

/-- A genuine small set of condition codes, obtained by wellordering the
condition type. The codes carry no forcing or satisfaction information. -/
def posetCode (P : Type u) (p : P) : ZFSet.{u} :=
  (Ordinal.typein (@WellOrderingRel P) p).toZFSet

theorem posetCode_injective (P : Type u) : Function.Injective (posetCode P) :=
  Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)

def conditionSet (P : Type u) : ZFSet.{u} := ZFSet.range (posetCode P)

def conditionEquiv (P : Type u) : P ≃ conditionSet P := Equiv.ofBijective
  (fun p => ⟨posetCode P p, ZFSet.mem_range.mpr ⟨p,rfl⟩⟩)
  ⟨fun _ _ h => posetCode_injective P (congrArg Subtype.val h),
    fun p => by
      obtain ⟨q,hq⟩ := ZFSet.mem_range.mp p.property
      exact ⟨q,Subtype.ext hq⟩⟩

namespace SymmetricSystem
variable {P : Type u} [PartialOrder P] {Γ : Type v} [Group Γ]
  (r : Γ →* (P ≃o P))

/-- Conjugating an honest order action by the coding equivalence. -/
def codedAction : ConditionAction.{u} Γ where
  conditions := conditionSet P
  perm := {
    toFun g := ((conditionEquiv P).symm.trans (r g).toEquiv).trans (conditionEquiv P)
    map_one' := by ext p; simp
    map_mul' := by intro g h; ext p; simp }

def ofOrderAction (F : Set (Subgroup Γ)) (hF : SupportFilter.IsNormalFilter F) :
    SymmetricSystem.{u} P Γ where
  action := codedAction r
  codeEquiv := conditionEquiv P
  order g p q := by
    change (conditionEquiv P).symm ((conditionEquiv P) ((r g) ((conditionEquiv P).symm ((conditionEquiv P) p)))) ≤
      (conditionEquiv P).symm ((conditionEquiv P) ((r g) ((conditionEquiv P).symm ((conditionEquiv P) q)))) ↔ _
    simp
  filter := F
  normal := hF

@[simp] theorem move_ofOrderAction (F : Set (Subgroup Γ)) (hF : SupportFilter.IsNormalFilter F)
    (g : Γ) (p : P) : (ofOrderAction r F hF).move g p = r g p := by
  change (conditionEquiv P).symm ((conditionEquiv P) ((r g) ((conditionEquiv P).symm ((conditionEquiv P) p)))) = _
  simp

@[simp] theorem code_ofOrderAction (F : Set (Subgroup Γ)) (hF : SupportFilter.IsNormalFilter F)
    (p : P) : (ofOrderAction r F hF).code p = posetCode P p := rfl

end SymmetricSystem
end
end PartitionConsistency.SetForcingNames



/-! ## Label -/

namespace PartitionConsistency.SetForcingNames.SymmetricSystem
universe u v w t
noncomputable section
variable {P : Type w} [PartialOrder P] [OrderTop P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

@[simp] theorem Name.smul_check (g : Γ) (x : ZFSet.{u}) :
    g • (Name.check (S := S) x) = Name.check x := by
  apply Subtype.ext
  exact ConditionAction.Name.smul_check (S.code_mem ⊤) g (S.code_top_fixed g) x

/-- Check names reflect ground equality at every condition. This uses
well-foundedness of actual sets, and does not presume a generic extension. -/
theorem eq_check_iff (x y : ZFSet.{u}) (p : P) :
    S.atomic.EqF p (Name.check x) (Name.check y) ↔ x = y := by
  suffices h : ∀ x y : ZFSet.{u}, ∀ p : P,
      S.atomic.EqF p (Name.check x) (Name.check y) → x = y from
    ⟨h x y p, fun h => h ▸ S.atomic.eq_refl p (Name.check x)⟩
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro y p he
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hm := (S.atomic.mem_congr (S.atomic.eq_refl p (Name.check z)) he).mp
        (S.check_mem_of_mem hz p)
      obtain ⟨r,_,a,ha,he'⟩ := (S.mem_check y (Name.check z) p).mp hm p le_rfl
      exact (ih z hz a r he').symm ▸ ha
    · intro hz
      have hm := (S.atomic.mem_congr (S.atomic.eq_refl p (Name.check z)) he).mpr
        (S.check_mem_of_mem hz p)
      obtain ⟨r,_,a,ha,he'⟩ := (S.mem_check x (Name.check z) p).mp hm p le_rfl
      exact ih a ha z r (S.atomic.eq_symm he') ▸ ha

@[simp] theorem mem_check_check (x y : ZFSet.{u}) (p : P) :
    S.atomic.MemF p (Name.check x) (Name.check y) ↔ x ∈ y := by
  refine ⟨fun h => ?_,fun h => S.check_mem_of_mem h p⟩
  obtain ⟨r,_,z,hz,he⟩ := (S.mem_check y (Name.check x) p).mp h p le_rfl
  rw [(S.eq_check_iff x z r).mp he]
  exact hz

omit [OrderTop P] in
/-- Exact transport of a set-sized collected entry family. -/
theorem collectRaw_move {ι : Type t} [Small.{u} ι]
    (f f' : ι → S.Name) (R R' : ι → P → Prop) (g : Γ) (e : Equiv.Perm ι)
    (hf : ∀ i, g • f i = f' (e i))
    (hR : ∀ i p, R i p ↔ R' (e i) (S.move g p)) :
    mapConditions (S.action.actCode g) (S.collectRaw f R) = S.collectRaw f' R' := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨ν,c,he,rfl⟩ := mem_mapConditions_iff.mp h
    obtain ⟨i,p,hi,rfl,rfl⟩ := (S.edge_collectRaw f R ν c).mp he
    refine (S.mem_collectRaw f' R' _).mpr ⟨e i,S.move g p,(hR i p).mp hi,?_⟩
    rw [← hf,Name.smul_val,S.actCode_code]
  · intro h
    obtain ⟨i,p,hi,rfl⟩ := (S.mem_collectRaw f' R' _).mp h
    apply mem_mapConditions_iff.mpr
    refine ⟨(f (e.symm i)).raw,S.code ((S.move g).symm p),?_,?_⟩
    · apply (S.edge_collectRaw f R _ _).mpr
      exact ⟨e.symm i,(S.move g).symm p,(hR _ _).mpr (by simpa using hi),rfl,rfl⟩
    · rw [S.actCode_code,OrderIso.apply_symm_apply]
      have hh := congrArg Name.raw (hf (e.symm i))
      simpa only [Name.smul_val,Equiv.apply_symm_apply] using congrArg (fun a => ZFSet.pair a (S.code p)) hh

end
end PartitionConsistency.SetForcingNames.SymmetricSystem


/-! ## FunctionName -/

namespace PartitionConsistency.SetForcingNames.SymmetricSystem
universe u v w
noncomputable section
variable {P : Type w} [Preorder P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

/-- Application is the forcing of the literal internal ordered-pair graph
formula. It does not replace a set function by an external function. -/
def App (p : P) (f x y : S.Name) : Prop :=
  S.Forces ![f,x,y] p (SetLanguage.edge 0 1 2)

theorem forces_edge {n} (v : Fin n → S.Name) (p : P) (f x y : Fin n) :
    S.Forces v p (SetLanguage.edge f x y) ↔ S.App p (v f) (v x) (v y) := by
  simp only [App, Forces, SetLanguage.edge, S.atomic.forceFormula_rename S.atomic_regular]
  have hv : v ∘ ![f,x,y] = ![v f,v x,v y] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

theorem app_mono {p q : P} {f x y : S.Name} (h : q ≤ p) (ha : S.App p f x y) :
    S.App q f x y := S.atomic.forceFormula_mono h ha

theorem app_congr {p : P} {f f' x x' y y' : S.Name}
    (hf : S.atomic.EqF p f f') (hx : S.atomic.EqF p x x') (hy : S.atomic.EqF p y y') :
    S.App p f x y ↔ S.App p f' x' y' := by
  apply S.atomic.forceFormula_tuple_congr
  intro i
  fin_cases i <;> assumption

theorem app_symmetry (g : Γ) (p : P) (f x y : S.Name) :
    S.App p f x y ↔ S.App (S.move g p) (g • f) (g • x) (g • y) := by
  have h := S.forces_symmetry g (SetLanguage.edge 0 1 2) ![f,x,y] p
  simpa only [S.forces_edge,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h

/-- The totality/uniqueness conjunct of the internal set-function sentence. -/
theorem functionOn_total {n} (v : Fin n → S.Name) (p : P) (f d : Fin n)
    (hf : S.Forces v p (SetLanguage.functionOn f d))
    (x : S.Name) {q : P} (hqp : q ≤ p) (hx : S.atomic.MemF q x (v d)) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : S.Name, S.App s (v f) x y ∧
      ∀ z : S.Name, ∀ t, t ≤ s → S.App t (v f) x z → S.atomic.EqF t z y := by
  simp only [Forces,SetLanguage.functionOn,S.atomic.forceFormula_rename S.atomic_regular,
    S.atomic.forceFormula_all S.atomic_regular,S.atomic.forceFormula_imp S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_equal,
    S.forces_edge] at hf
  exact hf.2 x q hqp hx

/-- Forced single-valuedness, with three unrestricted HS names as arguments. -/
theorem functionOn_unique {n} (v : Fin n → S.Name) (p : P) (f d : Fin n)
    (hf : S.Forces v p (SetLanguage.functionOn f d))
    (x y z : S.Name) (hx : S.atomic.MemF p x (v d))
    (hy : S.App p (v f) x y) (hz : S.App p (v f) x z) : S.atomic.EqF p y z := by
  apply S.atomic_regular.1 p y z
  intro q hqp
  obtain ⟨r,hrq,a,_,ha⟩ := S.functionOn_total v p f d hf x le_rfl hx q hqp
  exact ⟨r,hrq,S.atomic.eq_trans (ha y r le_rfl (S.app_mono (hrq.trans hqp) hy))
    (S.atomic.eq_symm (ha z r le_rfl (S.app_mono (hrq.trans hqp) hz)))⟩

theorem forces_nonempty {n} (v : Fin n → S.Name) (p : P) (a : Fin n) :
    S.Forces v p (SetLanguage.nonempty a) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : S.Name, S.atomic.MemF r x (v a) := by
  simp only [Forces,SetLanguage.nonempty,S.atomic.forceFormula_rename S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_mem]
  rfl

/-- Unpacking a choice function retains exactly the original graph formula. -/
theorem forces_choiceOn {n} (v : Fin n → S.Name) (p : P) (c a : Fin n) :
    S.Forces v p (SetLanguage.choiceOn c a) ↔
      S.Forces ![v c,v a] p (SetLanguage.functionOn 0 1) ∧
      ∀ x : S.Name, ∀ q, q ≤ p → S.atomic.MemF q x (v a) →
        ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : S.Name,
          S.App s (v c) x y ∧ S.atomic.MemF s y x := by
  simp only [Forces,SetLanguage.choiceOn,S.atomic.forceFormula_rename S.atomic_regular,
    S.atomic.forceFormula_all S.atomic_regular,S.atomic.forceFormula_imp S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,S.forces_edge]
  have hv : v ∘ ![c,a] = ![v c,v a] := by
    funext i
    fin_cases i <;> rfl
  simp [hv,Fin.snoc]

end
end PartitionConsistency.SetForcingNames.SymmetricSystem


/-! ## OrderedPair -/

namespace PartitionConsistency.SetForcingNames.SymmetricSystem
universe u v w
noncomputable section
variable {P : Type w} [PartialOrder P] [OrderTop P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

@[simp] theorem Name.smul_pair (g : Γ) (σ τ : S.Name) :
    g • σ.pair τ = (g • σ).pair (g • τ) := by
  apply Subtype.ext
  exact ConditionAction.Name.smul_pair (S.code_mem ⊤) g (S.code_top_fixed g) σ.val τ.val

/-- The equivariant name for the actual Kuratowski pair. -/
def Name.opair {S : SymmetricSystem.{u} P Γ} (σ τ : S.Name) : S.Name := (σ.pair σ).pair (σ.pair τ)

@[simp] theorem Name.smul_opair (g : Γ) (σ τ : S.Name) :
    g • σ.opair τ = (g • σ).opair (g • τ) := by simp [Name.opair]

theorem mem_pair_left (p : P) (σ τ : S.Name) : S.atomic.MemF p σ (σ.pair τ) :=
  (S.mem_pair σ τ σ p).mpr (fun q _ => ⟨q,le_rfl,Or.inl (S.atomic.eq_refl q σ)⟩)

theorem mem_pair_right (p : P) (σ τ : S.Name) : S.atomic.MemF p τ (σ.pair τ) :=
  (S.mem_pair σ τ τ p).mpr (fun q _ => ⟨q,le_rfl,Or.inr (S.atomic.eq_refl q τ)⟩)

theorem eq_pair_congr {p : P} {σ σ' τ τ' : S.Name}
    (hσ : S.atomic.EqF p σ σ') (hτ : S.atomic.EqF p τ τ') :
    S.atomic.EqF p (σ.pair τ) (σ'.pair τ') := by
  apply S.eq_of_same_members
  intro ν q hqp
  rw [S.mem_pair,S.mem_pair]
  constructor
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl (S.atomic.eq_trans h (S.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ))⟩
    · exact ⟨s,hsr,Or.inr (S.atomic.eq_trans h (S.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ))⟩
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl (S.atomic.eq_trans h
        (S.atomic.eq_symm (S.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ)))⟩
    · exact ⟨s,hsr,Or.inr (S.atomic.eq_trans h
        (S.atomic.eq_symm (S.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ)))⟩

theorem mem_singleton (p : P) (σ τ : S.Name) :
    S.atomic.MemF p σ (τ.pair τ) ↔ S.atomic.EqF p σ τ := by
  rw [S.mem_pair]
  constructor
  · intro h
    apply S.atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,h | h⟩ := h q hqp <;> exact ⟨r,hrq,h⟩
  · intro h q hqp
    exact ⟨q,le_rfl,Or.inl (S.atomic.eq_mono hqp h)⟩

theorem eq_pair_singleton {p : P} {σ τ ν : S.Name}
    (he : S.atomic.EqF p (σ.pair τ) (ν.pair ν)) :
    S.atomic.EqF p σ ν ∧ S.atomic.EqF p τ ν := by
  constructor
  · exact (S.mem_singleton p σ ν).mp
      ((S.atomic.mem_congr (S.atomic.eq_refl p σ) he).mp (S.mem_pair_left p σ τ))
  · exact (S.mem_singleton p τ ν).mp
      ((S.atomic.mem_congr (S.atomic.eq_refl p τ) he).mp (S.mem_pair_right p σ τ))

/-- Cancellation for unordered pairs with a common first entry. -/
theorem eq_pair_cancel_left {p : P} {σ τ ν : S.Name}
    (he : S.atomic.EqF p (σ.pair τ) (σ.pair ν)) : S.atomic.EqF p τ ν := by
  apply S.atomic_regular.1
  intro q hqp
  have hm := (S.atomic.mem_congr (S.atomic.eq_refl p τ) he).mp (S.mem_pair_right p σ τ)
  obtain ⟨r,hrq,h | h⟩ := (S.mem_pair σ ν τ p).mp hm q hqp
  · have hs := S.eq_pair_congr (S.atomic.eq_refl r σ) h
    have h' := S.atomic.eq_trans (S.atomic.eq_symm (S.atomic.eq_mono (hrq.trans hqp) he)) hs
    exact ⟨r,hrq,S.atomic.eq_trans h (S.atomic.eq_symm (S.eq_pair_singleton h').2)⟩
  · exact ⟨r,hrq,h⟩

theorem eq_opair_congr {p : P} {σ σ' τ τ' : S.Name}
    (hσ : S.atomic.EqF p σ σ') (hτ : S.atomic.EqF p τ τ') :
    S.atomic.EqF p (σ.opair τ) (σ'.opair τ') :=
  S.eq_pair_congr (S.eq_pair_congr hσ hσ) (S.eq_pair_congr hσ hτ)

/-- Injectivity of ordered-pair names is a forcing theorem, not an assumption
on the name quotient. -/
theorem eq_opair_iff {p : P} {σ σ' τ τ' : S.Name} :
    S.atomic.EqF p (σ.opair τ) (σ'.opair τ') ↔
      S.atomic.EqF p σ σ' ∧ S.atomic.EqF p τ τ' := by
  constructor
  · intro he
    have hσ : S.atomic.EqF p σ σ' := by
      apply S.atomic_regular.1
      intro q hqp
      have hm := (S.atomic.mem_congr (S.atomic.eq_refl p (σ.pair σ)) he).mp
        (S.mem_pair_left p (σ.pair σ) (σ.pair τ))
      obtain ⟨r,hrq,h | h⟩ := (S.mem_pair (σ'.pair σ') (σ'.pair τ') (σ.pair σ) p).mp hm q hqp
      · exact ⟨r,hrq,(S.eq_pair_singleton h).1⟩
      · exact ⟨r,hrq,S.atomic.eq_symm (S.eq_pair_singleton (S.atomic.eq_symm h)).1⟩
    refine ⟨hσ,?_⟩
    have h := S.atomic.eq_trans (S.atomic.eq_symm (S.eq_opair_congr hσ (S.atomic.eq_refl p τ))) he
    have h' := S.eq_pair_cancel_left h
    exact S.eq_pair_cancel_left h'
  · rintro ⟨hσ,hτ⟩
    exact S.eq_opair_congr hσ hτ

/-- The pure first-order unordered-pair formula agrees with the canonical name. -/
theorem forces_unorderedPair {n} (v : Fin n → S.Name) (p : P) (a x y : Fin n) :
    S.Forces v p (SetLanguage.unorderedPair a x y) ↔
      S.atomic.EqF p (v a) ((v x).pair (v y)) := by
  simp only [Forces,SetLanguage.unorderedPair,Formula.iff,
    S.atomic.forceFormula_rename S.atomic_regular,S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_disj,
    ForcingQuotient.AtomicData.forceFormula_equal]
  constructor
  · intro h
    apply S.eq_of_same_members
    intro ν q hqp
    rw [S.mem_pair]
    exact ⟨(h ν).1 q hqp,(h ν).2 q hqp⟩
  · intro he ν
    constructor
    · intro q hqp hm
      exact (S.mem_pair _ _ ν q).mp
        ((S.atomic.mem_congr (S.atomic.eq_refl q ν) (S.atomic.eq_mono hqp he)).mp hm)
    · intro q hqp hm
      exact (S.atomic.mem_congr (S.atomic.eq_refl q ν) (S.atomic.eq_mono hqp he)).mpr
        ((S.mem_pair _ _ ν q).mpr hm)

/-- The pure first-order Kuratowski-pair formula agrees with the canonical name. -/
theorem forces_orderedPair {n} (v : Fin n → S.Name) (p : P) (a x y : Fin n) :
    S.Forces v p (SetLanguage.orderedPair a x y) ↔
      S.atomic.EqF p (v a) ((v x).opair (v y)) := by
  simp only [Forces,SetLanguage.orderedPair,S.atomic.forceFormula_rename S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    S.forces_unorderedPair]
  constructor
  · intro h
    apply S.atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,A,h⟩ := h q hqp
    obtain ⟨s,hsr,B,hA,hB,hp⟩ := h r le_rfl
    exact ⟨s,hsr.trans hrq,S.atomic.eq_trans hp (S.eq_pair_congr hA hB)⟩
  · intro h q hqp
    refine ⟨q,le_rfl,(v x).pair (v x),?_⟩
    intro r hrq
    exact ⟨r,le_rfl,(v x).pair (v y),S.atomic.eq_refl _ _, S.atomic.eq_refl _ _,
      S.atomic.eq_mono (hrq.trans hqp) h⟩

/-- Internal application is literal membership of the Kuratowski-pair name. -/
theorem app_iff_mem_opair (p : P) (f x y : S.Name) :
    S.App p f x y ↔ S.atomic.MemF p (x.opair y) f := by
  simp only [App,Forces,SetLanguage.edge,S.atomic.forceFormula_rename S.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,S.forces_orderedPair]
  constructor
  · intro h
    apply S.atomic_regular.2
    intro q hqp
    obtain ⟨r,hrq,z,hm,he⟩ := h q hqp
    exact ⟨r,hrq,(S.atomic.mem_congr he (S.atomic.eq_refl r f)).mp hm⟩
  · intro h q hqp
    exact ⟨q,le_rfl,x.opair y,S.atomic.mem_mono hqp h,S.atomic.eq_refl _ _⟩

end
end PartitionConsistency.SetForcingNames.SymmetricSystem


/-! ## Orbit -/

namespace PartitionConsistency.SetForcingNames.SymmetricSystem
universe u v w t
noncomputable section
variable {P : Type w} [Preorder P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

/-- The forcing membership value of an arbitrary collected family. The
index type, not the ranks of its entries, is required to be small. -/
theorem mem_collect {ι : Type t} [Small.{u} ι] (f : ι → S.Name)
    (R : ι → P → Prop) (H : Subgroup Γ) (hH : H ∈ S.filter)
    (permutes : ∀ g ∈ H, ∀ i p, R i p → ∃ j,
      f j = g • f i ∧ R j (S.move g p)) (ν : S.Name) (p : P) :
    S.atomic.MemF p ν (S.collect f R H hH permutes) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i a, R i a ∧ r ≤ a ∧ S.atomic.EqF r ν (f i) := by
  constructor
  · intro hm q hqp
    obtain ⟨r,hrq,τ,a,he,hra,heq⟩ := S.mem_iff.mp hm q hqp
    obtain ⟨i,b,hR,hτ,hba⟩ := (S.edge_collectRaw f R τ.raw (S.code a)).mp he
    obtain rfl := S.code_injective hba
    exact ⟨r,hrq,i,b,hR,hra,(Name.ext hτ : f i = τ) ▸ heq⟩
  · intro h
    apply S.mem_iff.mpr
    intro q hqp
    obtain ⟨r,hrq,i,a,hR,hra,heq⟩ := h q hqp
    exact ⟨r,hrq,f i,a,(S.edge_collectRaw f R _ _).mpr ⟨i,a,hR,rfl,rfl⟩,hra,heq⟩

end
end PartitionConsistency.SetForcingNames.SymmetricSystem

end OAI
