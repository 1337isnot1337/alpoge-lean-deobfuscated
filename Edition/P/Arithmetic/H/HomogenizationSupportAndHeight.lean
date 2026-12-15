/- Reading edition
Defines two-variable homogenization, identifies its support and coefficients, and proves
homogeneity under a degree bound, evaluation at (1,t), and preservation of summed
coefficient heights.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {F : Type} [Field F]

def homogenize12 (D : ℕ) (p : F[X]) : BinaryPolynomial F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def homogenizeExponent5 (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma homogenizeExponent_apply_one (D k : ℕ) : homogenizeExponent5 D k 1 = k := by
  simp [homogenizeExponent5]

private lemma homogenizeExponent_injective (D : ℕ) : Function.Injective (homogenizeExponent5 D) := fun j k h => by
  simpa [homogenizeExponent_apply_one] using congrArg (· 1) h

private lemma coeff_homogenize_exponent (D : ℕ) (p : F[X]) (k : ℕ) :
    (homogenize12 D p).coeff (homogenizeExponent5 D k) = p.coeff k := by
  classical
  rw [homogenize12, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if homogenizeExponent5 D j = homogenizeExponent5 D k then p.coeff j else 0) = p.coeff k
  simp_rw [(homogenizeExponent_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_homogenize_of_ne_exponent (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, homogenizeExponent5 D k ≠ m) : (homogenize12 D p).coeff m = 0 := by
  classical
  rw [homogenize12, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_homogenize (D : ℕ) (p : F[X]) :
    (homogenize12 D p).support = p.support.map ⟨homogenizeExponent5 D, homogenizeExponent_injective D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra hNonzero
    simp only [not_exists, not_and] at hNonzero
    refine h (coeff_homogenize_of_ne_exponent D p fun k hk => ?_)
    subst hk
    exact hNonzero k (by rwa [coeff_homogenize_exponent] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [coeff_homogenize_exponent]

theorem homogenize_isHomogeneous4 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (homogenize12 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval_homogenize_one {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (homogenize12 D p) = p.eval₂ φ t := by
  rw [homogenize12, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem heightSum_homogenize [NumberField F] (D : ℕ) (p : F[X]) :
    multivariateCoeffHeightSum (homogenize12 D p) = ∑ k ∈ p.support, StatementData.ht (p.coeff k) := by
  rw [multivariateCoeffHeightSum, support_homogenize, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_homogenize_exponent]

end ArithmeticCore.PlaneModel2
