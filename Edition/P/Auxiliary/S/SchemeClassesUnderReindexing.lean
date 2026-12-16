/- Reading edition
Quotients finite standard local schemes by reindexing into the commutative monoid
SchemeClass under sum, descending monotone functionals and lifting class functions.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension

variable {ρ κ ρ' κ' RhoTwo KappaTwo2 : Type} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem is_standard_sum4 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex →
    Prop} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
    (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

theorem is_standard_diagonal [DecidableEq ρ] {Q : PartitionPath BinaryIndex → Prop} {x : ρ →
    PartitionPath BinaryIndex} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) :
    (PathScheme.diagonal x β).IsStandard Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure PreservesSchemeData (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem PreservesSchemeData.directSum {ρ₁ κ₁ RhoTwo2 KappaTwo : Type} {s : PathScheme BinaryIndex ρ κ} {s' :
    PathScheme BinaryIndex ρ' κ'} {t : PathScheme BinaryIndex ρ₁ κ₁}
    {t' : PathScheme BinaryIndex RhoTwo2 KappaTwo} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → RhoTwo2} {g₁ : κ₁ →
        KappaTwo} (h : PreservesSchemeData s s' e g)
    (h₁ : PreservesSchemeData t t' e₁ g₁) : PreservesSchemeData (s.directSum t) (s'.directSum t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]

theorem PreservesSchemeData.refl2 (s : PathScheme BinaryIndex ρ κ) : PreservesSchemeData s s id id := ⟨fun _ _ =>
    rfl, fun _ => rfl, fun _ => rfl⟩

theorem PreservesSchemeData.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : Functional BinaryIndex} (hf : IsSchemeMonotone I E f) {s : PathScheme BinaryIndex ρ κ} {s' :
        PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : PreservesSchemeData s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl : i = g i' := by
      by_contra hNe
      exact hi (Matrix.one_apply_ne hNe)
    exact ⟨(h.x i').symm, (h.β i').le⟩

def IsSchemeEquiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g :
    κ ≃ κ'), PreservesSchemeData s s' e g

theorem IsSchemeEquiv.refl2 (s : PathScheme BinaryIndex ρ κ) : IsSchemeEquiv s s := ⟨.refl _, .refl _, PreservesSchemeData.refl2 s⟩

theorem IsSchemeEquiv.symm {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (h : IsSchemeEquiv s s') :
    IsSchemeEquiv s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩

theorem IsSchemeEquiv.trans {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {s'' :
    PathScheme BinaryIndex RhoTwo KappaTwo2} (h : IsSchemeEquiv s s') (h' : IsSchemeEquiv s' s'') :
    IsSchemeEquiv s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩

theorem IsSchemeEquiv.directSum {ρ₁ κ₁ RhoTwo2 KappaTwo : Type} {s : PathScheme BinaryIndex ρ κ} {s' :
    PathScheme BinaryIndex ρ' κ'} {t : PathScheme BinaryIndex ρ₁ κ₁}
    {t' : PathScheme BinaryIndex RhoTwo2 KappaTwo} (h : IsSchemeEquiv s s') (h₁ : IsSchemeEquiv t t') :
        IsSchemeEquiv (s.directSum t) (s'.directSum t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.directSum h₁⟩

theorem sum_comm_equiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') : IsSchemeEquiv (s.directSum s') (s'.directSum s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩

theorem sum_assoc_equiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (s'' : PathScheme BinaryIndex RhoTwo KappaTwo2) :
    IsSchemeEquiv ((s.directSum s').directSum s'') (s.directSum (s'.directSum s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩

def empty2 : PathScheme BinaryIndex Empty Empty := PathScheme.diagonal Empty.elim Empty.elim

theorem empty_scheme_standard {Q : PartitionPath BinaryIndex → Prop} : empty2.IsStandard Q := is_standard_diagonal (fun j => j.elim) _

theorem empty_sum_equiv (s : PathScheme BinaryIndex ρ κ) : IsSchemeEquiv (empty2.directSum s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩

theorem IsSchemeEquiv.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : Functional BinaryIndex} (hf : IsSchemeMonotone I E f) {s : PathScheme BinaryIndex ρ κ} {s' :
        PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) (h : IsSchemeEquiv s s') : f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)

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

instance : Setoid (FiniteLocalScheme I E) := ⟨fun a b => IsSchemeEquiv a.s b.s, fun a => IsSchemeEquiv.refl2 a.s,
    IsSchemeEquiv.symm, IsSchemeEquiv.trans⟩

variable (I E) in
def SchemeClass : Type 1 := Quotient (inferInstance : Setoid (FiniteLocalScheme I E))

def mkSchemeClass [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme BinaryIndex ρ κ} (hs :
    s.IsStandard (Local2 I E)) : SchemeClass I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem SchemeClass.inductionOnRepresentative {p : SchemeClass I E → Prop} (a : SchemeClass I E) (h : ∀ {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ]
    {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)), p (mkSchemeClass hs)) : p a :=
  Quotient.inductionOn a fun a => h a.valid

instance : Add (SchemeClass I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨is_standard_sum4 a.valid b.valid⟩) fun _ _ h _ _ h' => IsSchemeEquiv.directSum h h'⟩

instance : Zero (SchemeClass I E) := ⟨mkSchemeClass empty_scheme_standard⟩

theorem class_add_class [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : PathScheme BinaryIndex ρ κ}
    {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E)) :
    mkSchemeClass hs + mkSchemeClass hs' = mkSchemeClass (is_standard_sum4 hs hs') := rfl

theorem SchemeClass.add_assoc2 (a b c : SchemeClass I E) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (sum_assoc_equiv _ _ _)

theorem SchemeClass.add_comm2 (a b : SchemeClass I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (sum_comm_equiv _ _)

theorem SchemeClass.zero_add2 (a : SchemeClass I E) : 0 + a = a := Quotient.inductionOn a fun _ => Quotient.sound (empty_sum_equiv _)

instance : AddCommMonoid (SchemeClass I E) where
  add_assoc := SchemeClass.add_assoc2
  zero_add := SchemeClass.zero_add2
  add_zero a := (SchemeClass.add_comm2 a 0).trans (SchemeClass.zero_add2 a)
  add_comm := SchemeClass.add_comm2
  nsmul := nsmulRec

def classFunctional (f : Functional BinaryIndex) (a : SchemeClass I E) : ℝ := f (Quotient.out a).s

theorem class_functional_mk [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : Functional BinaryIndex} (hf :
    IsSchemeMonotone I E f) {s : PathScheme BinaryIndex ρ κ}
    (hs : s.IsStandard (Local2 I E)) : classFunctional f (mkSchemeClass hs) = f s :=
  IsSchemeEquiv.eq hf (Quotient.out (mkSchemeClass hs)).valid hs (Quotient.mk_out (⟨hs⟩ : FiniteLocalScheme I E))

def schemeFunctional (Δ : SchemeClass I E → ℝ) : Functional BinaryIndex := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.IsStandard (Local2 I E)), a = mkSchemeClass hs)

theorem scheme_functional_apply [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : SchemeClass I E → ℝ) {s : PathScheme BinaryIndex ρ κ}
    (hs : s.IsStandard (Local2 I E)) : schemeFunctional Δ s = Δ (mkSchemeClass hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ)
    (_ : Fintype κ) (hs : s.IsStandard (Local2 I E)), a = mkSchemeClass hs) ⟨mkSchemeClass hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (IsSchemeEquiv.refl2 s)))

end AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension
