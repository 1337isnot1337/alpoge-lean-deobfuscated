/- Reading edition
Constructs a basis of Kähler differentials from coordinate differentials and, for finitely
many coordinates, a dual basis of derivations with explicit expansion formulas.
-/

import Mathlib

namespace SchemeGeometry
namespace CoordinateDerivations2

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]

section Coord

variable [Algebra (MvPolynomial ι k) S]

noncomputable def coord2 (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

theorem coord_def (i : ι) :
    coord2 k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl

end Coord

section Main

variable [Algebra (MvPolynomial ι k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

include ι

private theorem exists_differential_basis :
    ∃ b : Module.Basis ι S (KaehlerDifferential k S),
      ∀ i : ι, b i = KaehlerDifferential.D k S (coord2 k ι S i) := by
  have h : IsBaseChange S (KaehlerDifferential.map k k (MvPolynomial ι k) S) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) S
  refine ⟨(Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).map h.equiv, fun i => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, IsBaseChange.equiv_tmul, one_smul,
    KaehlerDifferential.map_D]
  rfl

noncomputable def differentialBasis : Module.Basis ι S (KaehlerDifferential k S) :=
  (exists_differential_basis k ι S).choose

@[simp] theorem differential_basis_apply (i : ι) :
    differentialBasis k ι S i = KaehlerDifferential.D k S (coord2 k ι S i) :=
  (exists_differential_basis k ι S).choose_spec i

theorem kaehler_differential_free : Module.Free S (KaehlerDifferential k S) :=
  Module.Free.of_basis (differentialBasis k ι S)

theorem kaehler_differential_finite [Finite ι] : Module.Finite S (KaehlerDifferential k S) :=
  Module.Finite.of_basis (differentialBasis k ι S)

theorem kaehler_differential_finite_presentation [Finite ι] :
    Module.FinitePresentation S (KaehlerDifferential k S) := by
  have : Module.Free S (KaehlerDifferential k S) := kaehler_differential_free k ι S
  have : Module.Finite S (KaehlerDifferential k S) := kaehler_differential_finite k ι S
  apply Module.finitePresentation_of_projective

private noncomputable def partialCoeff (i : ι) (s : S) : S :=
  (differentialBasis k ι S).repr (KaehlerDifferential.D k S s) i

private theorem partial_coeff_add (i : ι) :
    ∀ x y : S, partialCoeff k ι S i (x + y) = partialCoeff k ι S i x + partialCoeff k ι S i y := by
  intro x y
  show (differentialBasis k ι S).repr (KaehlerDifferential.D k S (x + y)) i
      = (differentialBasis k ι S).repr (KaehlerDifferential.D k S x) i
        + (differentialBasis k ι S).repr (KaehlerDifferential.D k S y) i
  rw [map_add, map_add, Finsupp.add_apply]

private theorem partial_coeff_smul (i : ι) :
    ∀ (c : k) (x : S),
      partialCoeff k ι S i (c • x) = (RingHom.id k) c • partialCoeff k ι S i x := by
  intro c x
  have h1 : c • x = algebraMap k S c * x := Algebra.smul_def c x
  have h2 : KaehlerDifferential.D k S (c • x)
      = algebraMap k S c • KaehlerDifferential.D k S x := by
    rw [h1, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  show (differentialBasis k ι S).repr (KaehlerDifferential.D k S (c • x)) i
      = c • (differentialBasis k ι S).repr (KaehlerDifferential.D k S x) i
  rw [h2, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]

private noncomputable def partialLinearMap (i : ι) : S →ₗ[k] S where
  toFun := partialCoeff k ι S i
  map_add' := partial_coeff_add k ι S i
  map_smul' := partial_coeff_smul k ι S i

private theorem partial_linear_map_leibniz (i : ι) :
    ∀ a b : S, partialLinearMap k ι S i (a * b)
      = a • partialLinearMap k ι S i b + b • partialLinearMap k ι S i a := by
  intro a b
  have h : KaehlerDifferential.D k S (a * b)
      = a • KaehlerDifferential.D k S b + b • KaehlerDifferential.D k S a :=
    (KaehlerDifferential.D k S).leibniz a b
  have h2 : (differentialBasis k ι S).repr (KaehlerDifferential.D k S (a * b)) i
      = a * (differentialBasis k ι S).repr (KaehlerDifferential.D k S b) i
        + b * (differentialBasis k ι S).repr (KaehlerDifferential.D k S a) i := by
    rw [h, map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h2

noncomputable def partialDerivation2 (i : ι) : Derivation k S S :=
  Derivation.mk' (partialLinearMap k ι S i) (partial_linear_map_leibniz k ι S i)

theorem partial_derivation_apply (i : ι) (s : S) :
    partialDerivation2 k ι S i s = (differentialBasis k ι S).repr (KaehlerDifferential.D k S s) i := rfl

@[simp] theorem partial_derivation_coord [DecidableEq ι] (i j : ι) :
    partialDerivation2 k ι S i (coord2 k ι S j) = if i = j then (1 : S) else 0 := by
  rw [partial_derivation_apply, ← differential_basis_apply k ι S j, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem partial_derivation_coord_self (i : ι) :
    partialDerivation2 k ι S i (coord2 k ι S i) = 1 := by
  rw [partial_derivation_apply, ← differential_basis_apply k ι S i, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem partial_derivation_coord_of_ne (i j : ι) (h : i ≠ j) :
    partialDerivation2 k ι S i (coord2 k ι S j) = 0 := by
  classical
  rw [partial_derivation_coord k ι S i j, if_neg h]

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_smul_derivations_apply (c : ι → S) (f : ι → Derivation k S S)
    (s : S) (t : Finset ι) :
    (∑ i ∈ t, c i • f i) s = ∑ i ∈ t, c i * f i s := by
  induction t using Finset.cons_induction_on
  · simp
  · rename_i a u hu ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

theorem span_partial_derivations_eq_top [Finite ι] :
    Submodule.span S (Set.range (partialDerivation2 k ι S)) = (⊤ : Submodule S (Derivation k S S)) := by
  obtain ⟨hι⟩ := nonempty_fintype ι
  refine Submodule.eq_top_iff'.mpr fun D => ?_
  have key : D = ∑ i : ι, D (coord2 k ι S i) • partialDerivation2 k ι S i := by
    ext s
    have h1 : ∑ i : ι, partialDerivation2 k ι S i s • KaehlerDifferential.D k S (coord2 k ι S i)
        = KaehlerDifferential.D k S s := by
      rw [← Module.Basis.sum_repr (differentialBasis k ι S) (KaehlerDifferential.D k S s)]
      exact Finset.sum_congr rfl fun i _ => by rw [differential_basis_apply, partial_derivation_apply]
    have h2 : D.liftKaehlerDifferential
        (∑ i : ι, partialDerivation2 k ι S i s • KaehlerDifferential.D k S (coord2 k ι S i))
        = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by rw [h1]
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h2
    rw [sum_smul_derivations_apply, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [key]
  exact sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem derivation_eq_sum_partials [Fintype ι] (D : Derivation k S S) :
    D = ∑ i : ι, D (coord2 k ι S i) • partialDerivation2 k ι S i := by
  ext s
  have hsum : (∑ i : ι, D (coord2 k ι S i) • partialDerivation2 k ι S i) s
      = ∑ i : ι, D (coord2 k ι S i) * partialDerivation2 k ι S i s :=
    sum_smul_derivations_apply k ι S (fun i => D (coord2 k ι S i))
      (partialDerivation2 k ι S) s Finset.univ
  rw [hsum]
  have h1 : D s = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
  have h2 : KaehlerDifferential.D k S s
      = ∑ i : ι, (differentialBasis k ι S).repr (KaehlerDifferential.D k S s) i
          • differentialBasis k ι S i :=
    ((differentialBasis k ι S).sum_repr (KaehlerDifferential.D k S s)).symm
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, differential_basis_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    ← partial_derivation_apply]
  exact mul_comm _ _

private theorem exists_derivation_basis [Fintype ι] [DecidableEq ι] :
    ∃ b : Module.Basis ι S (Derivation k S S), ∀ i : ι, b i = partialDerivation2 k ι S i := by
  have hli : LinearIndependent S (partialDerivation2 k ι S) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : (∑ i ∈ s, g i • partialDerivation2 k ι S i) (coord2 k ι S j) = 0 := by
      rw [hg]
      simp
    rw [sum_smul_derivations_apply k ι S g (partialDerivation2 k ι S)
      (coord2 k ι S j) s] at h0
    have key : ∑ i ∈ s, g i * partialDerivation2 k ι S i (coord2 k ι S j)
        = g j * partialDerivation2 k ι S j (coord2 k ι S j) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        rw [partial_derivation_coord_of_ne k ι S i j hij, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [key, partial_derivation_coord_self, mul_one] at h0
    exact h0
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span S (Set.range (partialDerivation2 k ι S)) :=
    (span_partial_derivations_eq_top k ι S).ge
  exact ⟨Module.Basis.mk hli homogeneous_eq_span_variable_pow, fun i => Module.Basis.mk_apply hli homogeneous_eq_span_variable_pow i⟩

noncomputable def derivationBasis3 [Fintype ι] [DecidableEq ι] :
    Module.Basis ι S (Derivation k S S) :=
  (exists_derivation_basis k ι S).choose

@[simp] theorem derivation_basis_apply2 [Fintype ι] [DecidableEq ι] (i : ι) :
    derivationBasis3 k ι S i = partialDerivation2 k ι S i :=
  (exists_derivation_basis k ι S).choose_spec i

theorem derivation_basis_repr [Fintype ι] [DecidableEq ι] (D : Derivation k S S) (i : ι) :
    (derivationBasis3 k ι S).repr D i = D (coord2 k ι S i) := by
  have hD : D = ∑ j : ι, D (coord2 k ι S j) • derivationBasis3 k ι S j := by
    simp only [derivation_basis_apply2]
    exact derivation_eq_sum_partials k ι S D
  conv_lhs => rw [hD]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Main

end CoordinateDerivations2
end SchemeGeometry
