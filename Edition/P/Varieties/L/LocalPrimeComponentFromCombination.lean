/- Reading edition
Derives local prime component data at a point from the combination system, using
embeddings of analytic germs with injective derivative and nonvanishing determinant of a
Jacobian minor.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.F.FormalLocalNormalFormsAndLifting

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem local_prime_component_of_combination : LocalAlgebraicityStatement → LocalPrimeComponent := fun h N c k _ G κ x h0 d =>
  DominatesNineAckIterates.exists_prime_localization_at_smooth_point G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end ProjectiveVarieties2
