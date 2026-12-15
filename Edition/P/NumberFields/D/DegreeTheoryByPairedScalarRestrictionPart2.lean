/- Reading edition
Combines the paired scalar restriction construction with its degree bound to obtain a
degree theory from a house-bounded integral plane basis.
-/

import P.NumberFields.P.PairExpansionHeightAndDegreeBoundsPart2

noncomputable section
namespace ArithmeticCore.NumberFields

theorem degree_theory_of_basis_change : DegreeTheoryFromBasisChange := fun _A d _F _ _ _ω e _B he scale2 =>
  ⟨PairedScalarRestriction.pairRestrictionDegreeTheory scale2.toArithmeticRestrictionOfScalars e d he, PairedScalarRestriction.scalar_restriction_degree_bound d scale2 he⟩

end ArithmeticCore.NumberFields
