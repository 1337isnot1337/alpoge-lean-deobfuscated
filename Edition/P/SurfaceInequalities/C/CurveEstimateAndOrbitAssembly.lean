/- Reading edition
Packages intersection, saturation, valuation and rational place results, then combines
them with geometric hypotheses to derive a finite-orbit condition and paired estimates.
-/

import P.Arithmetic.D.DualStatementFromValuationInputs
import P.SurfaceInequalities.L.LeadingDivisorMainTheorem
import P.SurfaceInequalities.L.LocalStatementFromQuantitativeInputs
import P.SurfaceInequalities.C.CoreBoundsFullAssembly
import P.SurfaceInequalities.F.FinalFrameExistenceAssembly
import P.SurfaceInequalities.M.MainImplicationsStatement
import P.SurfaceInequalities.V.ValuationBoxAssembly
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted
import P.SurfaceInequalities.G.GaussValuationAndHeightInputAssembly
import P.SurfaceInequalities.I.InterpolationChainFinalAssembly
import P.SurfaceInequalities.F.FinalToolkitAssembly
import P.SurfaceInequalities.C.CurveModelFinalStatement
import P.SurfaceInequalities.C.CurveFactsFromPlaceFacts
import P.SurfaceInequalities.C.CoreAssemblyChain
import P.SurfaceInequalities.M.MiyaokaYauInequalityTheorem
import P.SurfaceInequalities.R.RationalPlacesFactsAssemblyPart2
import P.SurfaceInequalities.S.ScaledLevelEstimatesAssembly
import P.SurfaceInequalities.L.LocalDropFinalAssembly
import P.SurfaceInequalities.B.BoundedFiberChainAssembly
import P.SurfaceInequalities.V.ValuationBoxEstimatesAssembly
import P.SurfaceInequalities.A.ArithmeticVolumeBoundAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open TangentFrame Inputs

theorem mainInputs_holds : MainInputs :=
  ⟨AuxiliaryCoordinates2.bogomolov_miyaoka_yau_ineq, ExistsParameterWitness.done, Inter.done, budget7.done, LocalDropAssembly.done, Val.additionLawsExistIff, Loc.done⟩

theorem rational_place_estimate_package : ArithmeticAssemblyInputs :=
  ⟨place_properties, curve_facts_of_place_facts, fun c p v m => core_bounds_from_inputs c p v v.normalization3 m.pole, core_of_inputs, HasDefinableGraph.additionLawsExistIff, HasBoundedFibers.additionLawsExistIff, CyclicGraphData.done, preperiodic_and_relative_volume_of_core⟩

theorem intersection_and_saturation_bounds : IntersectionPairingExistence ∧ LeadingDivisorExistence ∧ LeadingDivisorQuadraticBound :=
  ⟨Inter.done point_bound_inputs (ExistsParameterWitness.done point_bound_inputs), budget7.done point_bound_inputs AuxiliaryCoordinates2.bogomolov_miyaoka_yau_ineq⟩

theorem sheaf_bound_of_dependence (s : hasBasicBound.logDifferentialDependence) : DifferentialFormCriterion := mainInputs_holds.differentialFormCriterion_holds point_bound_inputs s

theorem paired_estimates_of_polynomial_input (s : hasBasicBound.logDifferentialDependence) (d : ChartDerivationReduction) : UniformPlaneHeightEstimate ∧ RelativeVolumeBound :=
  chain_of_normal mainInputs_holds rational_place_estimate_package point_bound_inputs (ValuedFunctionFields.Assembly6.done ValuedFunctionFields.block_data).2.2.1
    (CurveModuli.ResidueCriterionForApproximation.done point_bound_inputs.degreeSub point_bound_inputs.saturated_of_lift_base point_bound_inputs.tail4) s d

theorem second_effective_companion (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2) : HodgeIndexProperty.ArithmeticPrerequisites :=
  have v := mainInputs_holds.additionLawsExistIff point_bound_inputs
  have c := rational_place_estimate_package.valuationData3 point_bound_inputs.saturated_of_lift_base place_properties v (curve_facts_of_place_facts place_properties)
  have p := Scheme.rounding_balance_identity k point_bound_inputs.saturated_of_lift_base
  ⟨point_bound_inputs.saturated_of_lift_base, v, Val.taylor_valuation_bound_holds Val.gauss_norm_properties_proof, place_properties, c, valuation_bound_assembly_holds point_bound_inputs.saturated_of_lift_base c.eq, galois_action_facts_holds point_bound_inputs.saturated_of_lift_base place_properties, k, w,
    p.schemeData2, p.schemeComparison, p.isGalois2, p.varietyData, p.varietyBounds, p.valuationExtension, p.schemeExtension, p.towerInput3, p.expTower, p.toImportedCharts,
    p.chartData6, p.good_reduction_has_model⟩

theorem baseChange_property (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2) : DegreeBoundsNonemptyAndBoundedBelow := (HodgeIndexProperty.done (second_effective_companion k w)).1

theorem cases_of_input_bound (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2) (p : ∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g)
    (s : hasBasicBound.logDifferentialDependence) (d : ChartDerivationReduction) : UniformCurveHeightEstimate ∧ DegreeDifferenceLocalWeightBound :=
  ⟨Scheme.done k point_bound_inputs.saturated_of_lift_base p (paired_estimates_of_polynomial_input s d).1, (HodgeIndexProperty.done (second_effective_companion k w)).2 p (paired_estimates_of_polynomial_input s d).2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory
