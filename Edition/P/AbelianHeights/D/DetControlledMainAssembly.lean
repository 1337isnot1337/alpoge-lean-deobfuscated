/- Reading edition
Assembles the Witt-vector derivation lift, coordinate weight bounds and finite
nonvanishing results into the uniform cone bound, then derives the root-level cone
conclusion for every positive dimension g.
-/

module
public import P.AbelianHeights.C.ChartNormBoundAssembly
public import P.AbelianHeights.W.WittSecondCoefficientDerivation
public import P.AbelianHeights.B.BoundedDegreeWeightedRepresentatives
public import P.AbelianHeights.W.WittVectorLiftFromPDerivation
public import P.AbelianHeights.W.WittCoordinateWeightBound
public import P.AbelianHeights.W.WittCoefficientConeAssembly
public import P.AbelianHeights.R.RootLevelWittEvaluation

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem cone_uniform_bound_holds : wittNonvanishingFamilyExists :=
  cone_bound_assembly witt_coeff_one_isTwistedDerivation (witt_lift_of_second_coeff_derivation witt_coeff_one_isTwistedDerivation)
    (witt_coordinate_weight_bound weighted_rep_degree_bounded) finite_family_nonvanishing

theorem cone_conclusion_of_positive_dim : regularCentersOfPresentations :=
  root_level_assembly cone_uniform_bound_holds

end ArithmeticCore.AbelianHeights2.SlotRelation
