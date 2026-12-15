/- Reading edition
Uses coordinate insertion on the degree m monomials to obtain integral spanning and
residue separation statements for homogeneous elements of a polynomial ideal.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.H.HomogeneousIntegralCoordinates

set_option autoImplicit false
theorem ProjectiveVarieties2.D.homogeneous_summand_of_insertion : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.homogeneousIntegralSpan := fun _ N m _ _ O I => ProjectiveVarieties2.D.SpanReduction.exists_integral_homogeneous_basis_reduction O (SmoothHypersurfaces2.degreeMonomials N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
