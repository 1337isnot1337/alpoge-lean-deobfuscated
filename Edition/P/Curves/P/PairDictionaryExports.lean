/- Reading edition
Assembles the collected ingredients and re-exports the dictionary statements for pointed
divisor pairs, covering divisor ideals, radical ideals, genus zero models and good
reduction criteria.
-/

import P.Curves.S.ShafarevichBaseInputProjections
import P.Curves.C.CurvePrerequisitesAssembly
import P.Curves.R.RiemannRochForLaurentPoleSpaces
import P.Curves.V.ValuationChartTransferAndModelConstruction
import P.Curves.S.ScaledAutomorphismLeadingCoefficients
import P.Curves.U.UnramifiedIntegralClosureOverDVR
import P.Curves.L.LaurentReductionAndPoleParameters
import P.Curves.L.LaurentOrderValuationsAndIntegrality
import P.Curves.C.CoproductChartsAndClosedImmersions
import P.Curves.G.GenericFiberMapsAndIntegralDenominators
import P.Curves.V.ValuationCentersOnAuxiliaryCharts
import P.Curves.L.LocalReductionOfIntegralCharts
import P.Curves.R.RingEquivTransportOfAlgebraicity
import P.Curves.S.SmoothIntegralClosuresFromGoodReduction
import P.Curves.G.GenusZeroGeneratorCriterion
import P.Curves.G.GaussValuationAndRationalModelReduction
import P.Curves.G.GenusZeroModelFromRationalReduction
import P.Curves.S.StageBoundsOfGenusZero
import P.Curves.U.UnramifiedQuotientsAndPointSeparation
import P.Curves.F.FunctionFieldOfOpenImmersion
import P.Curves.U.UnramifiedAdjoinRootCriterion
import P.Curves.S.SeparableVanishingAssembly
import P.Curves.G.GeneratorCriterionAssembly
import P.Curves.U.UnramifiedTransferAlongIsomorphisms
import P.Curves.V.VanishingSetsViaValuations
import P.Curves.R.ResidueKernelsAndPoleStageData
import P.Curves.G.GoodReductionOfSingletonCurvePairs
import P.Curves.P.PoleOrderSpacesAndClosure
import P.Curves.N.NormalizedChartComparisonInput
import P.Curves.M.MarkedGermUniquenessAndLifting
import P.Curves.M.MarkedGermValuationComparison
import P.Curves.M.ModelConstructionOfCompatibility
import P.Curves.V.ValuativeIntegralityModuloIntersection
import P.Curves.R.ResidueRepresentativesOfStages
import P.Curves.R.ResidueDegreesFromLocalRings
import P.Curves.N.NormalizedChartResidueComparison

namespace ArithmeticCore.SmoothCurveData

theorem all_ingredients : MainHypotheses2 where
  inputAlpha := pole_order_degree_closure
  inputBeta := genus_zero_generator_criterion_holds
  inputGamma := pole_space_assembly
  inputDelta := smooth_model_of_good_reduction
  inputEpsilon := residue_field_transport
  inputZeta := integral_series_assembly
  inputEta := model_construction_input_holds
  inputTheta := model_compatibility_input_holds
  inputIota := model_construction_of_compatibility
  inputKappa := marked_germ_assembly
  inputLambda := integral_closure_unramified_assembly
  inputMu := ValuativeIntegralityReduction
  inputNu := generator_criterion_assembly
  inputXi := scaled_auto_assembly
  inputOmicron := PoleDataFromPoleOrder
  inputPi := unramified_transfer_assembly
  inputRho := unramified_adjoin_root_iff_unit_discr
  rationalModelReduction := rational_model_reduction
  inputSigma := genus_zero_model_of_rational_reduction
  inputTau := step_bounds_of_prerequisites
  inputUpsilon := residue_degrees_of_prerequisites
  inputPhi := open_immersion_function_field_input
  inputChi := normalized_chart_comparison_input_holds
  inputPsi := local_reduction_input_of_prereqs
  inputOmega := local_reduction_compatibility
  auxAlpha := local_reduction_auxiliary_input
  auxBeta := residue_comparison_normalized_charts
  auxGamma := local_reduction_integral_charts
  auxDelta := stage_data_of_pole_and_residue
  auxEpsilon := separable_vanishing_assembly
  auxZeta := stage_representatives_of_residues
  auxEta := stage_bounds_of_genus_zero
  auxTheta := rational_reduction_assembly
  auxIota := AuxiliaryNonvanishing

theorem pair_dictionary : AuxiliaryNonvanishingResults := all_ingredients.top (curve_construction_steps.before curve_prerequisites_assembly)

theorem divisor_ideal_exists : DivisorIdealExists := pair_dictionary.divisor_ideal_exists

theorem divisor_of_radical_ideal : RadicalIdealGivesDivisor := pair_dictionary.divisor_of_radical_ideal

theorem values6 : PointEquivAlgHom := pair_dictionary.values

theorem genus_zero_monic_model : GenusZeroMonicModels := pair_dictionary.genus_zero_monic_model

theorem pair_good_reduction_iff : PairGoodReductionCriteria := pair_dictionary.pair_good_reduction_iff

theorem curve_good_reduction_iff : GoodReductionCriteria := pair_dictionary.curve_good_reduction_iff

end ArithmeticCore.SmoothCurveData
