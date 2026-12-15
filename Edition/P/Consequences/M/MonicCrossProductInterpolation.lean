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
    (hF₁ : F₁.Monic) (hFOneDegree : F₁.natDegree = 2 * n₁ + 1) (hMonicE : E₁.Monic)
    (hEOneDegree : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (hFTwoDegree : F₂.natDegree = 2 * n₂ + 1)
    (hMonicESecond : E₂.Monic) (hETwoDegree : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (hEvalRelation2 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (hMonicESecond.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (hMonicE.pow e)
  have hDegLeft : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (hMonicESecond.pow e), natDegree_pow, natDegree_pow, hFOneDegree, hETwoDegree]
    ring
  have hDegRight : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (hMonicE.pow e), natDegree_pow, natDegree_pow, hFTwoDegree, hEOneDegree]
    ring
  have hPolyEq : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using hEvalRelation2 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (hDegLeft ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (hDegRight ▸ hS))
  refine ⟨?_, hPolyEq⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, hPolyEq]
  rw [coeff_C_mul, coeff_C_mul, ← hDegLeft, hP.coeff_natDegree, hDegLeft, ← hDegRight, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end ArithmeticResults.DegreeTheory
