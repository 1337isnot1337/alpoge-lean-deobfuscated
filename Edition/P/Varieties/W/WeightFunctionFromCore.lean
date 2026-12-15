/- Reading edition
Constructs, from the core package, a weight function on valuation subrings agreeing with a
prescribed multiplicity and taking value one when coordinates are integral, as packaged in
the target statement.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.P.PoleOrderLevelFunction

set_option autoImplicit false
namespace ProjectiveVarieties2.K
theorem exists_weight_function_of_core : ImportedAssumptions → ExistsCompatibleWeighting := fun o Ω _ _ _ _ _ _ _ _ _ _ _ _ _ y μ _ tb hBasis _ hWeight hCompat =>
  ⟨PoleOrderLevel.poleOrderLevel Ω y μ, PoleOrderLevel.model_of_poleOrder o.finite_log_jacobian_witnesses o.left_supplement_of_base o.valuation_div_eq_one_iff o.dvr_of_transcendence_center o.hOrderBound9 o.hDerivSetup tb hBasis hWeight.2.1 hCompat, PoleOrderLevel.level_one_eq_mu_of_integral hWeight.2.1, fun _ _ _ _ _ _ h => if_pos h⟩
end ProjectiveVarieties2.K
