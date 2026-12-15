/- Reading edition
Constructs a period matrix and an invertible complex change of coordinates relating a
lattice with integral imaginary pairing to the standard symplectic form.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.S.SymplecticRiemannFormBasis
set_option autoImplicit false

theorem CanonicalHeights2.P.period_matrices_of_integral_pairing : CanonicalHeights2.IntegralPolarizationPeriodReduction := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := CanonicalHeights2.P.SymplecticRiemannFormBasis.reduction_main k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
