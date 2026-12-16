/- Reading edition
Instantiates the main parameter reduction with an explicit base growth function, proving
an explicit height inequality and a Vojta-type bound, and comparing level step counts with
tower bounds.
-/

import P.Arithmetic.E.ExplicitMainBoundInstances
import P.Arithmetic.E.ExplicitTowerBoundConclusions
import P.Arithmetic.L.LevelGrowthTowerBound

namespace ArithmeticCore.ExplicitTowerBounds
open ArithmeticCore.V ArithmeticCore.EffectiveTranscendence

theorem explicit_height_inequality : DegreeUniformAtlasHeightBound := by
  have h := main_reduction_of_parameters tower_height_reduction_steps _ _ germ_bound_explicit
  beta_reduce at h
  have closed := (inequality_consequences (tower_parameter_bounds arithmetic_proof_inputs.baseGrowth)).2
  unfold finalTowerBound at closed
  exact closed h

theorem effective_vojta_inequality : GlobalHeightInequality3 := (main_consequences tower_height_reduction_steps).2.2 explicit_height_inequality

theorem level_step_le_tower_bound (g j : ℕ) : AtlasAssembly.auxiliaryBound5 g j ≤ AtlasAssembly.atlasPlaceTowerBound g j :=
  level_growth_bound arithmetic_proof_inputs.baseGrowth g j

end ArithmeticCore.ExplicitTowerBounds
