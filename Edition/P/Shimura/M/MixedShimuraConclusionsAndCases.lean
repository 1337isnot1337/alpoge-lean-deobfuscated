/- Reading edition
Combines a parameter witness with the assembled results to obtain Zilber–Pink and the
direct, shared and terminal statements, and collects three auxiliary conclusions.
-/

import P.Shimura.M.MixedShimuraZilberPinkAssembly
import P.Shimura.T.ThreeMixedShimuraConclusions
import P.Shimura.T.TopLevelZilberPinkAssembly

set_option autoImplicit false
namespace MixedShimura3.ZilberPinkAssembly
open PureShimura2
theorem direct_shared_and_terminal_of_zp (h : ∃ S, uniformKernelLevelBound S) : ZilberPink2 ∧ graphZilberPink ∧ maximalAtypicalFinite ∧ heckeDenseIsWeaklySpecial := ⟨zilber_pink_of_exists_parameter h, h.elim fun S e =>
  C.direct_shared_and_terminal_of_zp geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (heights_statement ⟨⟩) (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (lie_input_of_heights ⟨⟩) (auxiliary_lie_input ⟨⟩) (lie_input_of_height_consequence ⟨⟩) (eq_zero_of_zsmul_eq_zero2 ⟨⟩) (model_state_input ⟨⟩) (model_compatibility ⟨⟩) (model_height_consequence ⟨⟩) (base_structure_input ⟨⟩) (derived_linear_input ⟨⟩) (structural_identity ⟨⟩) (product_coefficient_result ⟨⟩) (projective_variety_input ⟨⟩) (structural_consequence ⟨⟩) (combined_lie_result ⟨⟩) (model_input ⟨⟩) (height_reduction_result ⟨⟩)
    S (parameter_reduction_result ⟨⟩ S) (combined_result_of_parameter ⟨⟩ S e) (zilber_pink_of_exists_parameter h)⟩
theorem cases : zilberPinkTransfer ∧ FinalAssembly.HasArithmeticDomainModel ∧ zilberPinkConsequences := ⟨zilber_pink_transfer ⟨⟩, FinalAssembly.core_of_hypotheses geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs, FinalAssembly.final_theorem geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs⟩
end MixedShimura3.ZilberPinkAssembly
