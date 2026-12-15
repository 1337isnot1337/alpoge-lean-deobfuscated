/- Reading edition
Bounds the valuation of a specialized monic polynomial root by a power of the largest
weighted coordinate displacement under the stipulated coefficient conditions.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.P.PolynomialTranslationEvaluation
public import P.Consequences.S.SupremumOfRootsBounds
public import P.Consequences.W.WeightedVanishingValuationBound
public import P.Consequences.R.RootValuationBound

@[expose] public section

namespace ArithmeticResults

open scoped NNReal

theorem puiseux_root_bound : puiseuxRootBound := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint hdeg hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with hrDef
  have hr1 : r ≤ 1 := iSup_root_le_one e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from le_iSup_root_pow e he (fun j => v (x j - x₀ j)) k
  have hpPow : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have hDegBound : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine root_valuation_le_of_coeff_bound v _ (r ^ μ₀) y hpPow (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, hDegBound, ← pow_mul]
  have hFormula := eval_translate_eq_eval_add x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at hFormula
  rw [← hFormula]
  refine eval_valuation_le_of_weighted_degree v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact hdeg i m hm

end ArithmeticResults
