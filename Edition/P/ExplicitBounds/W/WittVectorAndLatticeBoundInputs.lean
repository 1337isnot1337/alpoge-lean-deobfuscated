/- Reading edition
Collects characteristic p results for Witt vector constructions and derives the existence
of linearly independent lattice vectors satisfying explicit coordinate bounds.
-/

import P.ExplicitBounds.W.WittPolynomialMapRegularity
import P.ExplicitBounds.F.FourierLatticeApproximation
import P.ExplicitBounds.I.IndependentVectorsFromLatticeCovering
import P.ExplicitBounds.A.AuxiliaryPolynomialConstraintCounts

namespace ArithBounds

theorem witt_coordinate_results : Construction6.wittToolkit :=
  WittRegularity.jump_iterate_property

theorem exists_bounded_independent_vectors : ShortFullRankVectors :=
  ArithBounds.shortFullRankVectors_of_approximation ArithBounds.latticeApproximation_holds

theorem holds_of_charP :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      Construction6.wittFramePolynomialExists p K :=
  WeightedMonomials.auxiliary_polynomial_existence

end ArithBounds
