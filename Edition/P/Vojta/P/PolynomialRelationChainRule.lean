/- Reading edition
Differentiates a vanishing multivariate polynomial relation and isolates the contribution
from its distinguished variable using the polynomial chain rule.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial

namespace PolynomialRelationChainRule

theorem derivation_aeval_eq_sum_pderiv11 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (p : MvPolynomial ι ℤ) :
    d (aeval x p) = ∑ i, aeval x (pderiv i p) * d (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C n =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact d.map_intCast n
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      mul_one, mul_zero, map_add, apply_ite, map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end PolynomialRelationChainRule

theorem derivation_of_polynomial_relation : PolynomialRelationChainRule := by
  intro K _ _ σ _ y f Q d hQ
  have h := PolynomialRelationChainRule.derivation_aeval_eq_sum_pderiv11 (fun o : Option σ ↦ o.elim f y) d Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  have hc : ∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q) =
      ∑ i, aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q) * d (y i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  linear_combination -h + hc

end ArithmeticCore.V.AtlasAssembly
