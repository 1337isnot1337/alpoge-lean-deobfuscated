/- Reading edition
Expands the multivariate image of a bivariate polynomial into monomials and bounds each
monomial's total degree, deducing that a bivariate total degree bound r gives total degree
at most r.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace BivariateTotalDegreeBound

lemma toMv_monomial_expansion (G : ℚ[X][X]) : doublingHom G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold doublingHom
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma monomial_totalDegree_le (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end BivariateTotalDegreeBound

open BivariateTotalDegreeBound in
theorem total_degree_bound_holds : BivariateTotalDegreeBound := by
  intro G r hG
  rw [toMv_monomial_expansion]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (monomial_totalDegree_le _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
