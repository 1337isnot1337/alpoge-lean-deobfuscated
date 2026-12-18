/- Reading edition
Proves that an exponential polynomial over ℂ with distinct nonzero bases vanishing at every
natural number has every coefficient polynomial equal to zero. The proof applies a finite
vanishing criterion with length equal to the sum of polynomial degrees plus one per term.
-/

import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.E.ExponentialPolynomialInitialVanishing

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem exp_poly_coefficients_unique : ExpPolyVanishingUnique := by
  intro s β Q hβ hS hQ
  exact exp_poly_initial_vanishing ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ hS le_rfl
    fun k _ => hQ k

end ArithmeticCore.Roth2.Positivity2
