/- Reading edition
Assembles the arithmetic inputs, auxiliary package, and box estimates into the full bundle
of quantitative inputs used throughout the local estimate.
-/

import P.Arithmetic.F.FinalAssemblyGroundToLocalRing
import P.Arithmetic.S.StatementsAssembly
import P.Arithmetic.F.FinalDependencyAssembly
import P.SurfaceInequalities.B.BranchIdealsAndIntegralSpans

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open ValuedFunctionFields

theorem jump_iterate_property (k : GaloisBasis) (l : ProjectiveLineToolkit) (v : Val.BoxEstimates) : AuxiliaryInputs :=
  have G : GlobalGeometryInputs := ⟨k.saturated_of_lift_base, k.degreeSub, k.taylorGaussNorm⟩
  have K := k.loc
  have W := k.form
  have hMidValuation := SemistableReduction2.mid_valuation_characterization G K (SemistableReduction2.germ_uniqueness_of_generic_roots G K W)
  have st := SemistableReduction2.short_chain_slope_formula G K
  have ta := SemistableReduction2.node_units_and_expansions G K W
  ⟨k, K, LocalData.laurent_parametrization_holds G K.gaussSum K.cover2 K.coord K.factor, Statements3.csinf_eq_of_is_least_basis_bound, hMidValuation,
    SemistableReduction2.split_data_exists_holds G K (SemistableReduction2.exists_rational_places_of_generator k.saturated_of_lift_base) hMidValuation, SemistableReduction2.insertion_skeleton_exists, SemistableReduction2.inserted_model_exists,
    SemistableReduction2.insertion_preserves_reduction G K hMidValuation (SemistableReduction2.split_integrality_criterion_holds G K (SemistableReduction2.mid_integrality_criterion_holds G K)),
    SemistableReduction2.insertion_preserves_witt_weight G K (SemistableReduction2.split_slope_formula_holds G K hMidValuation), SemistableReduction2.insertion_preserves_orthogonal G K,
    SemistableReduction2.contracted_model_exists G K (SemistableReduction2.chain_expansions_exist G K ta (SemistableReduction2.degree_two_expansion_product G K W st (SemistableReduction2.degree_two_twist_data_exists G K ta)))
      (SemistableReduction2.contraction_skeleton_exists K.skel) (SemistableReduction2.contracted_model_invariants G K st (SemistableReduction2.short_chain_integrality_holds G K)),
    l.rings, l.one, l.deg, l.mul, l.invertible2, l.exists_common_approximant, v⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
