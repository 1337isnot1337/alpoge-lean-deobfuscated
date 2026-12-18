/- Reading edition
Builds a commutative monoid of standard local schemes modulo equivariant basis changes,
shows sums are compatible and monotone functionals descend, and lifts functions on classes
back to scheme functionals.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ConeCover

variable {ρ κ ρ' κ' rhoNext kappaNext : Type} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem is_standard_sum4 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop} {s : PathScheme BinaryIndex ρ κ}
    {s' : PathScheme BinaryIndex ρ' κ'}
    (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

theorem is_standard_diagonal [DecidableEq ρ] {Q : PartitionPath BinaryIndex → Prop} {x : ρ → PartitionPath BinaryIndex} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (PathScheme.diagonal x β).IsStandard Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure PreservesSchemeData (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem PreservesSchemeData.directSum {ρ₁ κ₁ RhoTwo2 KappaTwo : Type} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {t : PathScheme BinaryIndex ρ₁ κ₁}
    {t' : PathScheme BinaryIndex RhoTwo2 KappaTwo} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → RhoTwo2} {g₁ : κ₁ → KappaTwo}
    (h : PreservesSchemeData s s' e g)
    (h₁ : PreservesSchemeData t t' e₁ g₁) : PreservesSchemeData (s.directSum t) (s'.directSum t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [PathScheme.directSum, PathScheme.glueWith, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem PreservesSchemeData.refl2 (s : PathScheme BinaryIndex ρ κ) : PreservesSchemeData s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem PreservesSchemeData.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : Functional BinaryIndex} (hf : IsSchemeMonotone I E f) {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard
    (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : PreservesSchemeData s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [Matrix.one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def IsSchemeEquiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), PreservesSchemeData s s' e g

theorem IsSchemeEquiv.refl2 (s : PathScheme BinaryIndex ρ κ) : IsSchemeEquiv s s := by
  exact ⟨.refl _, .refl _, .refl2 s⟩

theorem IsSchemeEquiv.symm {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (h : IsSchemeEquiv s s') : IsSchemeEquiv s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem IsSchemeEquiv.trans {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {s'' : PathScheme BinaryIndex rhoNext kappaNext} (h : IsSchemeEquiv s s')
    (h' : IsSchemeEquiv s' s'') :
    IsSchemeEquiv s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem IsSchemeEquiv.directSum {ρ₁ κ₁ RhoTwo2 KappaTwo : Type} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {t : PathScheme BinaryIndex ρ₁ κ₁}
    {t' : PathScheme BinaryIndex RhoTwo2 KappaTwo} (h : IsSchemeEquiv s s') (h₁ : IsSchemeEquiv t t') : IsSchemeEquiv (s.directSum t) (s'.directSum t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.directSum h₁⟩

theorem sum_comm_equiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') : IsSchemeEquiv (s.directSum s') (s'.directSum s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem sum_assoc_equiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (s'' : PathScheme BinaryIndex rhoNext kappaNext) :
    IsSchemeEquiv ((s.directSum s').directSum s'') (s.directSum (s'.directSum s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def empty2 : PathScheme BinaryIndex Empty Empty := PathScheme.diagonal Empty.elim Empty.elim

theorem empty_scheme_standard {Q : PartitionPath BinaryIndex → Prop} : empty2.IsStandard Q := by
  exact ⟨nofun, nofun⟩

theorem empty_sum_equiv (s : PathScheme BinaryIndex ρ κ) : IsSchemeEquiv (empty2.directSum s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem IsSchemeEquiv.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : Functional BinaryIndex} (hf : IsSchemeMonotone I E f) {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard
    (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) (h : IsSchemeEquiv s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure FiniteLocalScheme : Type 1 where
  {ρ : Type}
  {κ : Type}
  [fintypeRho : Fintype ρ]
  [decEqRho : DecidableEq ρ]
  [fintypeKappa2 : Fintype κ]
  {s : PathScheme BinaryIndex ρ κ}
  valid : s.IsStandard (Local2 I E)

attribute [instance] FiniteLocalScheme.fintypeRho FiniteLocalScheme.decEqRho FiniteLocalScheme.fintypeKappa2

instance : Setoid (FiniteLocalScheme I E) := ⟨fun a b => IsSchemeEquiv a.s b.s, fun a => IsSchemeEquiv.refl2 a.s, IsSchemeEquiv.symm, IsSchemeEquiv.trans⟩

variable (I E) in
def SchemeClass : Type 1 := Quotient (inferInstance : Setoid (FiniteLocalScheme I E))

def weightLevelSet [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard
    (Local2 I E)) : SchemeClass I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem SchemeClass.indicator2 {p : SchemeClass I E → Prop} (a : SchemeClass I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)), p (weightLevelSet hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (SchemeClass I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨is_standard_sum4 a.valid b.valid⟩) fun _ _ h _ _ h' => IsSchemeEquiv.directSum h h'⟩

instance : Zero (SchemeClass I E) := ⟨weightLevelSet empty_scheme_standard⟩

theorem class_add_class [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : PathScheme BinaryIndex ρ κ}
    {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E)) :
    weightLevelSet hs + weightLevelSet hs' = weightLevelSet (is_standard_sum4 hs hs') := rfl

theorem SchemeClass.add_assoc2 (a b c : SchemeClass I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (sum_assoc_equiv x.s y.s z.s)

theorem SchemeClass.add_comm2 (a b : SchemeClass I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (sum_comm_equiv x.s y.s)

theorem SchemeClass.zero_add2 (a : SchemeClass I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (empty_sum_equiv x.s)

instance : AddCommMonoid (SchemeClass I E) where
  add_assoc := SchemeClass.add_assoc2
  zero_add := SchemeClass.zero_add2
  add_zero a := (SchemeClass.add_comm2 a 0).trans (SchemeClass.zero_add2 a)
  add_comm := SchemeClass.add_comm2
  nsmul := nsmulRec

def classFunctional (f : Functional BinaryIndex) (a : SchemeClass I E) : ℝ := f (Quotient.out a).s

theorem class_functional_mk [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : Functional BinaryIndex} (hf : IsSchemeMonotone I E f)
    {s : PathScheme BinaryIndex ρ κ}
    (hs : s.IsStandard (Local2 I E)) : classFunctional f (weightLevelSet hs) = f s := by
  exact IsSchemeEquiv.eq hf (Quotient.out (weightLevelSet hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : FiniteLocalScheme I E))

def schemeFunctional (Δ : SchemeClass I E → ℝ) : Functional BinaryIndex := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.IsStandard (Local2 I E)), a = weightLevelSet hs)

theorem scheme_functional_apply [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : SchemeClass I E → ℝ) {s : PathScheme BinaryIndex ρ κ}
    (hs : s.IsStandard (Local2 I E)) : schemeFunctional Δ s = Δ (weightLevelSet hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨weightLevelSet hs, _, _, _, hs, rfl⟩ : ∃ a : SchemeClass I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.IsStandard (Local2 I E)), a = weightLevelSet hs)
  exact congrArg Δ (h.trans (Quotient.sound (IsSchemeEquiv.refl2 s)))

end AuxiliaryTheory.PlanarValuation.ConeCover
