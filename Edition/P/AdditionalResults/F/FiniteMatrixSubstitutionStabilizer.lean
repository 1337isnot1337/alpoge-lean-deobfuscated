/- Reading edition
Combines matrix substitution and lattice hypotheses to prove finiteness of the general
linear group stabilizer of a polynomial satisfying the specified conditions.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.F.FiniteStabilizerOfNondegenerateForm

set_option autoImplicit false
theorem ProjectiveVarieties2.D.finite_matrix_substitution_stabilizer : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.finiteStabilizer3 := fun o _ _ _ _ _ _ _ _ _ _ h => h.trans.elim fun _ => ProjectiveVarieties2.D.StabilizerFiniteness.finite_stabilizer_of_det_ne_zero o.linearSubst4 o.latticeInput
