/- Reading edition
Rules out equality between the pullback of a prime homogeneous cubic and any scalar
multiple of its power under the stated map hypotheses.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.C.CubicExclusionFromAlgebraicReductions
set_option autoImplicit false

theorem SupplementaryConditions.TraceForms.pullback_prime_cubic_ne_smul_pow : SupplementaryConditions.TraceForms.NoInvariantCubic := fun _ _ _ _ f d q c a b e => SupplementaryConditions.Construction17.no_invariant_cubic f q d a b ⟨c, e⟩
