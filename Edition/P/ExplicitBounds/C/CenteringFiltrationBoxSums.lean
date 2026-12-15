/- Reading edition
Shows that centering commutes with the binary box sum of filtrations on a complete valued
lattice.
-/

import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition

namespace ArithBounds.FiltrationCentering
open AuxiliaryTheory MetricCone

theorem centered_box_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left,
    MetricCone.box_comm, Filtration2.translate2_translate2, Filtration2.degree_box, neg_add_rev]

end ArithBounds.FiltrationCentering
