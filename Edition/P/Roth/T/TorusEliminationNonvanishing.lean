/- Reading edition
Defines explicit degree, height and root bounds and proves the torus-elimination
polynomial built from bounded algebraic coefficients does not vanish at real points beyond
that root bound.
-/

import P.Roth.T.TorusEliminantDegreeBound
import P.Roth.N.NumberFieldRootAndEliminantBounds
import P.Roth.P.PolynomialEvaluationAndHeightInterpolation

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

def eliminationDegree2 (s D₀ E : ℕ) : ℕ :=
  (2 * exponentRange s D₀) ^ s * ((monomialCountBound s D₀ + 1) * E)

def eliminationHeight (s m D₀ E h : ℕ) : ℕ :=
  interpolationHeightBound (eliminationDegree2 s D₀ E) (determinantHeightBound ((2 * exponentRange s D₀) ^ s)
    (monomialCountBound s D₀) (coeffHeightBound s m D₀ (evaluationHeightBound E h (eliminationDegree2 s D₀ E))))

def eliminationRootBound (d s m D₀ E h : ℕ) : ℕ :=
  (eliminationDegree2 s D₀ E + 1) * 3 ^ (2 * d * eliminationHeight s m D₀ E h)

theorem torusElimination_eval_ne_zero {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (hDegLe98 : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, scalarHeight ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (eliminationRootBound (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (torusEliminationPolynomial D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (torusEliminationPolynomial D₀ c e).natDegree ≤ eliminationDegree2 s D₀ E :=
    torus_eliminant_nat_degree_le D₀ E c e hDegLe98
  have hEvalBound : ∀ j ≤ eliminationDegree2 s D₀ E, scalarHeight ((torusEliminationPolynomial D₀ c e).eval (j : K)) ≤
      (determinantHeightBound ((2 * exponentRange s D₀) ^ s) (monomialCountBound s D₀)
        (coeffHeightBound s m D₀ (evaluationHeightBound E h (eliminationDegree2 s D₀ E))) : ℕ) := fun j hj =>
    torus_eliminant_eval_height_le D₀ _ c e he (j : K) fun i =>
      height_eval_nat_cast_le (hDegLe98 i) (hh i) hj
  have hcoeff : ∀ t, scalarHeight ((torusEliminationPolynomial D₀ c e).coeff t) ≤
      (eliminationHeight s m D₀ E h : ℕ) := fun t => coeff_height_le_of_eval_height_le hn hEvalBound t
  refine eval_ne_zero_of_root_bound_lt σ (torus_elimination_polynomial_ne_zero D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold eliminationRootBound
  push_cast
  gcongr

end ArithmeticCore.Roth2.Positivity2
