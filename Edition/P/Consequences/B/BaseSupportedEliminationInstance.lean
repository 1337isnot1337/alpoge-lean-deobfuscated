/- Reading edition
Proves the base-supported elimination power statement by packaging previously constructed
order, stabilizer, count, tower system, and theta components into a single structure.
-/

module
public import P.Consequences.T.TorsionThetaSectionConstruction
public import P.Consequences.T.ThetaProductSectionsAndJetSeparation
public import P.Consequences.E.EntireFunctionJetEmbedding
public import P.Consequences.P.PrimitiveIntegralTorsionProjections
public import P.Consequences.T.ThetaSectionSpaceRankBounds
public import P.Consequences.T.ThetaFunctionExistence
public import P.Consequences.T.TorsionPointInjectivityModLattice
public import P.Consequences.F.FormalizingAnalyticTranslationIdentities
public import P.Consequences.T.ThetaWeightedTranslationExpansion
public import P.Consequences.T.ThetaSectionZeroMultiplicityBound
public import P.Consequences.B.BinarySeriesOrderAndTaylorShift
public import P.Consequences.F.FormalDerivativeIdealDichotomy
public import P.Consequences.F.FiltrationLiftingAndTowerAssembly

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

theorem base_supported_elimination_power : VanishingOrderSubgroupBound :=
  torsion_multiplicity_of_inputs
    { order := binary_series_order_criteria
      degreeBound33 := formal_dichotomy_of_order
      count := filtration_surjectivity_holds
      jetLaws := entire_jet_laws
      core6 := formal_translation_from_jets
      theta := exists_theta_function
      zeros := section_zero_bound
      finiteZeros := section_space_laws_of_zero_bound
      translation := translation_expansion_of_section_laws
      jetEstimates := jet_separation_holds
      sectionDichotomy := main_reduction_holds
      torsionSection := torsion_section_construction_holds
      line := integral_projection_bound
      distinct := torsion_point_injective }

end ArithmeticResults.EllipticTorsionTheory
