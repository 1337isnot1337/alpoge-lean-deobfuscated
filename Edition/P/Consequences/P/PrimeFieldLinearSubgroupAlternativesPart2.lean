/- Reading edition
Classifies subgroups of GL2 over a prime field by containment of SL2, a bounded projective
order case, or a matrix intertwining condition up to scalars.
-/

module

public import P.Consequences.P.PrimeFieldMatrixSubgroupTrichotomyPart2
public import P.Consequences.P.PrimeFieldLinearSubgroupTrichotomy

@[expose] public section

namespace ArithmeticResults

theorem gl_two_subgroup_alternatives : MatrixSubgroupTrichotomy :=
  fun p _ G ↦ gl2_prime_field_subgroup_trichotomy p G

end ArithmeticResults
