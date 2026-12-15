/- Reading edition
Uses agreement at more points than the degree bound to identify two scaled polynomial
cross products and their scalar multipliers.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem eq_of_monic_cross_products_on_finset {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (hFOneDegree : F₁.natDegree = 2 * n₁ + 1) (hWithin : E₁.Monic)
    (hEOneDegree : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (hFTwoDegree : F₂.natDegree = 2 * n₂ + 1)
    (hESecond : E₂.Monic) (hETwoDegree : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (hVal2 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (hESecond.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (hWithin.pow e)
  have hNatDegEq : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (hESecond.pow e), natDegree_pow, natDegree_pow, hFOneDegree, hETwoDegree]
    ring
  have hQAux : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (hWithin.pow e), natDegree_pow, natDegree_pow, hFTwoDegree, hEOneDegree]
    ring
  have auxiliaryBlockCompatibility : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using hVal2 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (hNatDegEq ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (hQAux ▸ hS))
  refine ⟨?_, auxiliaryBlockCompatibility⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, auxiliaryBlockCompatibility]
  rw [coeff_C_mul, coeff_C_mul, ← hNatDegEq, hP.coeff_natDegree, hNatDegEq, ← hQAux, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end ArithmeticResults.DegreeTheory
