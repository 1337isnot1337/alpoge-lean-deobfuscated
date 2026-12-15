/- Reading edition
Collects previously proved component statements about homogeneous maps and related
estimates into a single bundle of supporting conditions, then derives the main degree
statements from that bundle.
-/

import P.AdditionalResults.P.ProofIngredientsInstance
import P.AdditionalResults.H.HomogeneousMapsOfTheProjectiveLine
import P.AdditionalResults.C.ConjugationOfHomogeneousPlaneMaps
import P.AdditionalResults.H.HeightUnderFieldExtension
import P.AdditionalResults.B.BaseChangeOfHomogeneousMaps
import P.AdditionalResults.I.InverseDegreeHeightBounds
import P.AdditionalResults.C.CanonicalHeightConvergence
import P.AdditionalResults.C.CoprimePowerBasisHeightBounds
import P.AdditionalResults.C.CanonicalHeightIterationAssembly
import P.AdditionalResults.B.BinaryFormsAndFieldOfDefinition
import P.AdditionalResults.P.PowerOfWParameterSchedule
import P.AdditionalResults.D.DiscriminantToUniformBound
import P.AdditionalResults.O.OrbitHeightReductionAssembly
import P.AdditionalResults.P.PreperiodicBoundFromHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

theorem Resultant3.supporting_conditions_hold : Resultant3.ReductionChain3 where
  m0 := M.homogeneous_map_basic_facts
  m1 := M.logHeight_base_change_scaling
  hStepBound27 := M.log_height_image_error_bound
  hBound2_2 := Resultant3.hBound2_2
  commutatorBound2 := M.conjugation_compat_of_assumptions
  keyEst := M.exists_homogeneous_map_iterate
  localBound7 := M.small_height_points_property
  hExpansion13 := M.exists_base_change
  hProductBound13 := M.base_change_compat_holds
  approxScheme := M.approximation_scheme_holds
  fieldDescent := M.field_of_definition_descent
  fibreCard _ := M.fibre_card_le_degree
  f1 := Resultant3.exists_equalizer_of_bilinear_relation
  f2 := Resultant3.exists_power_parameters
  uniform_bound_of_discr_estimates := Resultant3.uniform_bound_of_discr_estimates
  height_bound_reduction := Resultant3.height_bound_reduction
  normalized_representative_exists := Resultant3.normalized_representative_exists
  hCombined3 := Resultant3.hCombined3

theorem heightBoundAtDim_holds (de : ℕ) : UniformSmallHeightPointBound de := Resultant3.uniform_small_height_point_bound Resultant3.proof_ingredients_hold Resultant3.supporting_conditions_hold de

theorem main_bound_of_components (de : ℕ) : preperiodicCountBound de :=
  have hBound2_2 := Resultant3.hBound2_2 M.homogeneous_map_basic_facts (M.log_height_image_error_bound C.siegel_small_kernel_vector M.homogeneous_map_basic_facts)
  Resultant3.preperiodic_bound_of_height_bound M.homogeneous_map_basic_facts hBound2_2 (Resultant3.normalized_representative_exists hBound2_2 (M.conjugation_compat_of_assumptions M.homogeneous_map_basic_facts hBound2_2)) de (heightBoundAtDim_holds de)

end TwoEmbeddingInterpolation
