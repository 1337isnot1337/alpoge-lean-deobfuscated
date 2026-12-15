/- Reading edition
Constructs a global invertible matrix and an integer multiplier satisfying two local
integrality bounds for prescribed matrices trivial outside a finite set of places.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.G.GlobalLatticeApproximationBounds
set_option autoImplicit false

namespace SmoothHypersurfaces2

theorem global_matrix_approximation_bound : BoundedMatrixApproximation := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, hProdB, hScaledLe, hb⟩ := BoundedLatticeApproximation.exists_gl_bounded_lattice_approximation (BoundedLatticeApproximation.exists_ideal_element_dvd_bounded_multiple K) S g hg
  rw [h] at hScaledLe
  exact ⟨γ, b, hProdB, hScaledLe.trans (BoundedLatticeApproximation.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end SmoothHypersurfaces2
