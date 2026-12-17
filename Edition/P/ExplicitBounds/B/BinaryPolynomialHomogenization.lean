/- Reading edition
Defines homogenization of a univariate polynomial to a stated degree in two variables.
It proves homogeneity when the polynomial degree is at most that degree, evaluation
at (1, t), the support correspondence, and the coefficient height sum identity.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {F : Type} [Field F]

def homogenizeToDegree4 (D : ℕ) (p : F[X]) : BinaryPolynomial F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def homogenizationExponent (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma homogenized_exponent_one (D k : ℕ) : homogenizationExponent D k 1 = k := by
  simp [homogenizationExponent]

private lemma homogenization_exponent_injective (D : ℕ) : Function.Injective (homogenizationExponent D) := fun j k h => by
  simpa [homogenized_exponent_one] using congrArg (· 1) h

private lemma coeff_homogenize_on_exponent (D : ℕ) (p : F[X]) (k : ℕ) :
    (homogenizeToDegree4 D p).coeff (homogenizationExponent D k) = p.coeff k := by
  classical
  rw [homogenizeToDegree4, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if homogenizationExponent D j = homogenizationExponent D k then p.coeff j else 0) = p.coeff k
  simp_rw [(homogenization_exponent_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_homogenize_on_eq_zero (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, homogenizationExponent D k ≠ m) : (homogenizeToDegree4 D p).coeff m = 0 := by
  classical
  rw [homogenizeToDegree4, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_homogenize_on (D : ℕ) (p : F[X]) :
    (homogenizeToDegree4 D p).support = p.support.map ⟨homogenizationExponent D, homogenization_exponent_injective D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra hNonzero
    simp only [not_exists, not_and] at hNonzero
    refine h (coeff_homogenize_on_eq_zero D p fun k hk => ?_)
    subst hk
    exact hNonzero k (by rwa [coeff_homogenize_on_exponent] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [coeff_homogenize_on_exponent]

theorem homogenize_is_homogeneous2 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (homogenizeToDegree4 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval_homogenize_on_one {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (homogenizeToDegree4 D p) = p.eval₂ φ t := by
  rw [homogenizeToDegree4, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem sourceHP_homogenize_on [NumberField F] (D : ℕ) (p : F[X]) :
    multivariateCoeffHeightSum (homogenizeToDegree4 D p) = ∑ k ∈ p.support, StatementData.ht (p.coeff k) := by
  rw [multivariateCoeffHeightSum, support_homogenize_on, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_homogenize_on_exponent]

end ArithBounds.FunctionFieldReduction
