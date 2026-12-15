/- Reading edition
Combines auxiliary results extracted from a common input to establish the encoding
conclusion and derives it from a stronger hypothesis.
-/

import P.SpecialSubvarieties.A.AuxiliaryEncodingForIntertwinerLifting
import P.SpecialSubvarieties.F.FinitenessStatementAssembly
import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge

open FinitenessBranchBridge in
theorem FinitenessBranchBridge.encoding_of_auxiliary_input (o : Hypotheses) : PureShimura2.MonodromySemisimplicity :=
  PureShimura2.baseMultiplicity.encoding_of_auxiliary_input (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) ZilberPinkAssembly2.norm_sq_variation_bounds (aux_final_consequence o) (bridge_domain_step_input o) (bridge_level_step_input o) (number_field_height_props o)
    (size_bound o) (rank_structure o) fun S => aux_flag_consequence o S (flag_branch_scheme o S) (companion_branch_scheme o S) (effective_companion_assembly o S)
theorem FinitenessBranchBridge.encoding_of_combined_input : AnalyticNumberTheoryInputs.OrthogonalToBoth → PureShimura2.MonodromySemisimplicity := fun h => FinitenessBranchBridge.encoding_of_auxiliary_input ⟨h.finite_coord_valuations_below_one, h.ch⟩
