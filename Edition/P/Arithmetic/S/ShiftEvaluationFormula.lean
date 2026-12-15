/- Reading edition
Proves that evaluating the shifted bivariate polynomial at (x, y) equals evaluating the
original at (x + a, y + b), by rewriting nested evaluation through composed evaluation
homomorphisms.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

private theorem eval_eval_eq_eval2 (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem shift_evalEval_formula : ShiftEvalFormula := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, eval_eval_eq_eval2, eval_eval_eq_eval2, eval_C, eval₂_map, hφ, eval_C]

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
