/- Reading edition
Assembles the branch-wise finiteness hypotheses with previously established estimates to
derive a witness for some branch, then the preliminary finiteness statement and the full
finiteness statement.
-/

import P.PureShimura.F.FinitenessTheoremAssembly
import P.SpecialSubvarieties.Z.ZilberPinkFinalAssembly

set_option autoImplicit false
namespace ZilberPinkAssembly2

theorem norm_sq_variation_bounds : PureShimura2.FiniteCoords.Environment :=
  have o : Hypotheses := ⟨⟩
  ⟨succ_step_input o, primary_structure_derived o, auxiliary_estimate_input o, combined_primary_estimate o, secondary_estimate_input o, binary_polynomial_input o, flag_transfer_consequence o, refined_flag_consequence o, succ_flag_consequence o,
    paired_flag_transfer o, base_frame_input o, base_frame_consequence o, canonical_heights_holds o, frame_from_lie_and_n o, frame_n_consequence o, frame_lie_n_bound o, frame_lie_consequence o, frame_constant_input o,
    lie_pair_consequence o, prime_filtration_valuation o, n_side_input o, finitely_generated_base o, curve_valuation_ratio o, local_expansion_closure o, preliminary_consequence2 o, reduction_transfer o, primary_structure_finiteness o,
    step_index_canonical o, local_product_expansion o, local_expansion_estimate o, local_expansion_basis o, left_base_supplement2 o, coordinate_selection_consequence o, numerical_bounds2 o, aux_degree_approximation o,
    scale_chain o, iterated_contraction o⟩
theorem hcLe2 (h : ∀ S, PureShimura2.uniformKernelLevelBound S) : ∃ S, PureShimura2.torsionLevelFromThreeBounds S := Nonempty.elim (rank_structure ⟨⟩) fun S =>
  ⟨S, aux_flag_consequence ⟨⟩ S (h S) (height_branch_assembly ⟨⟩ S (h S)) (effective_companion_assembly ⟨⟩ S)⟩

theorem pre_finiteness_statement_holds (h : ∀ S, PureShimura2.uniformKernelLevelBound S) : PureShimura2.MainStatements := PureShimura2.FiniteCoords.finiteness_companion norm_sq_variation_bounds (local_expansion_subring ⟨⟩) (zilber_pink_main h) (hcLe2 h)
theorem finiteness_statement_holds (h : ∀ S, PureShimura2.uniformKernelLevelBound S) : PureShimura2.FinitenessConclusions := PureShimura2.FiniteCoords.finiteness norm_sq_variation_bounds (local_expansion_subring ⟨⟩) (zilber_pink_main h) (hcLe2 h)

end ZilberPinkAssembly2
