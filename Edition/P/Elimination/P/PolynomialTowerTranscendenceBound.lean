/- Reading edition
Identifies a univariate polynomial ring over a multivariate polynomial ring with a ring
having one extra variable to bound algebraically independent families.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciples

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem polynomialDependence : PolynomialTranscendenceBound := by
  intro L σ _ _ v hAlgIndep
  have h := hAlgIndep.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end ArithmeticCore.PolynomialElimination
