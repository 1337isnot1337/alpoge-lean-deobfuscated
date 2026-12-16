/- Reading edition
Identifies generated submodules up to reindexing by bijections. Block sums give the
quotient an additive commutative monoid structure, and finite renamings act distributively.
-/

module

public import P.Auxiliary.S.SubmoduleBlockCalculusAndTau

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

structure GeneratedSubmoduleRep (A : ArithmeticModel) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.Generated S
attribute [instance] GeneratedSubmoduleRep.fin

variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : ArithmeticModel) : Setoid (GeneratedSubmoduleRep A) where
  r x y := ∃ e : x.ι ≃ y.ι, reindexSub e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, reindex_refl _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, reindex_trans, e.self_trans_symm, reindex_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← reindex_trans, h, h']⟩ }

def GeneratedClass (A : ArithmeticModel) : Type 1 := Quotient (inferInstance : Setoid (GeneratedSubmoduleRep A))

def submoduleClass (S : A.M.Sub ι) (h : A.Generated S) : GeneratedClass A := Quotient.mk _ ⟨ι, S, h⟩

theorem classOf_eq_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : submoduleClass S h = submoduleClass S' h' ↔
    ∃ e : ι ≃ κ, reindexSub e S = S' :=
  Quotient.eq

theorem class_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.Generated S) (h') : submoduleClass (reindexSub e S) h' = submoduleClass S h :=
  (classOf_eq_iff.2 ⟨e, rfl⟩).symm

theorem class_eq_of_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : submoduleClass S h = submoduleClass S' h' := by subst e; rfl

@[elab_as_elim]
theorem GeneratedClass.inductionOnClass {P : GeneratedClass A → Prop} (h : ∀ (ι : Type) [Fintype ι]
    (S : A.M.Sub ι) (h : A.Generated S), P (submoduleClass S h))
    (a : GeneratedClass A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem directSum_respects_equiv ⦃x x' : GeneratedSubmoduleRep A⦄ (h : x ≈ x') ⦃y y' : GeneratedSubmoduleRep A⦄ (h' : y ≈ y') :
    (⟨_, blockSum2 x.S y.S, generated_direct_sum x.word y.word⟩ : GeneratedSubmoduleRep A) ≈ ⟨_, blockSum2 x'.S y'.S,
        generated_direct_sum x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [reindex_sumCongr_blockSum, h, h']⟩

instance : Add (GeneratedClass A) := ⟨Quotient.map₂ (fun x y => ⟨_, blockSum2 x.S y.S,
    generated_direct_sum x.word y.word⟩) directSum_respects_equiv⟩
instance : Zero (GeneratedClass A) := ⟨submoduleClass (⊥ : A.M.Sub Empty) generated_bot⟩

theorem class_directSum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Generated S) (h' : A.Generated S') (h'') :
    submoduleClass (blockSum2 S S') h'' = submoduleClass S h + submoduleClass S' h' := rfl

theorem GeneratedClass.add_comm2 (a b : GeneratedClass A) : a + b = b + a := by
  induction a using GeneratedClass.inductionOnClass
  induction b using GeneratedClass.inductionOnClass
  exact classOf_eq_iff.2 ⟨_, reindex_blockSum_comm _ _⟩

theorem GeneratedClass.add_assoc2 (a b c : GeneratedClass A) : a + b + c = a + (b + c) := by
  induction a using GeneratedClass.inductionOnClass
  induction b using GeneratedClass.inductionOnClass
  induction c using GeneratedClass.inductionOnClass
  exact classOf_eq_iff.2 ⟨_, reindex_blockSum_assoc _ _ _⟩

theorem empty_class_add [IsEmpty ι] {S : A.M.Sub ι} (h : A.Generated S) (a : GeneratedClass A) : submoduleClass S h + a = a := by
  induction a using GeneratedClass.inductionOnClass
  exact classOf_eq_iff.2 ⟨_, reindex_empty_blockSum _ _⟩

instance : AddCommMonoid (GeneratedClass A) where
  add_assoc := GeneratedClass.add_assoc2
  add_comm := GeneratedClass.add_comm2
  zero_add := empty_class_add _
  add_zero a := (GeneratedClass.add_comm2 a 0).trans (empty_class_add _ a)
  nsmul := nsmulRec

theorem empty_class_eq_zero [IsEmpty ι] {S : A.M.Sub ι} (h : A.Generated S) : submoduleClass S h = 0 :=
  (add_zero _).symm.trans (empty_class_add h 0)

theorem action_respects_equiv (g : finiteRenamingGroup CoordSlot) ⦃x y : GeneratedSubmoduleRep A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, generated_action g x.word⟩ : GeneratedSubmoduleRep A) ≈ ⟨_, (A.act.hom g).app _ y.S,
        generated_action g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).mapComm _ _).symm.trans (congrArg _ h)⟩

instance : SMul (finiteRenamingGroup CoordSlot) (GeneratedClass A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, generated_action g x.word⟩) (action_respects_equiv g)⟩

theorem smul_class (g : finiteRenamingGroup CoordSlot) {S : A.M.Sub ι} (h : A.Generated S) :
    g • submoduleClass S h = submoduleClass ((A.act.hom g).app ι S) (generated_action g h) := rfl

instance : MulAction (finiteRenamingGroup CoordSlot) (GeneratedClass A) where
  one_smul a := by
    induction a using GeneratedClass.inductionOnClass
    exact class_eq_of_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using GeneratedClass.inductionOnClass
    exact class_eq_of_eq (A.act.mul g h _ _) _ _

theorem GeneratedClass.smul_add2 (g : finiteRenamingGroup CoordSlot) (a b : GeneratedClass A) :
    g • (a + b) = g • a + g • b := by
  induction a using GeneratedClass.inductionOnClass
  induction b using GeneratedClass.inductionOnClass
  exact class_eq_of_eq (app_blockSum _ _ _) _ _

end AuxiliaryTheory.GeneratedSubmoduleCone
