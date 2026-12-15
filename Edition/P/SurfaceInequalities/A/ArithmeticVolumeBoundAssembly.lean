/- Reading edition
Combines geometric, valuation and local estimates with arithmetic inputs to derive two
global volume bounds for curves over number fields.
-/

import P.SurfaceInequalities.M.MainTheoremFromAllInputs
import P.SurfaceInequalities.L.LocalEstimateChainAssembly
import P.SurfaceInequalities.Q.QuantitativeInputsAssembly
import P.SurfaceInequalities.M.MainImplicationAssembly
import P.SurfaceInequalities.M.MainImplicationsEncoding
import P.SurfaceInequalities.G.GeometricInputsForDegreeEstimates
import P.SurfaceInequalities.I.IntersectionPairingFinalAssembly
import P.SurfaceInequalities.U.UniformFrameFinalAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open ValuedFunctionFields TangentFrame

structure MainInputs : Prop where
  bogomolov_miyaoka_yau_ineq : TopCharacteristicQuadraticBound
  line : GaloisBasis → ProjectiveLineToolkit
  inter : GaloisBasis → ProjectiveLineToolkit → IntersectionPairingExistence
  leadingDivisorData : GaloisBasis → TopCharacteristicQuadraticBound → LeadingDivisorExistence ∧ LeadingDivisorQuadraticBound
  sheaf : GaloisBasis → ProjectiveLineToolkit → hasBasicBound.logDifferentialDependence → IntersectionPairingExistence → LeadingDivisorExistence → LeadingDivisorQuadraticBound → DifferentialFormCriterion
  val : FunctionFieldInputs → DerivationLiftProperty → GluingAndGenusBound.AlgebraicValuationExtension → GluingAndGenusBound.FrameDifferentOrder → Val.BoxEstimates
  cert : Loc.AuxiliaryInputs → LocalData

structure ArithmeticAssemblyInputs : Prop where
  place : PlaceProperties
  placeData2 : PlaceProperties → PointPrerequisites
  valuationData3 : FunctionFieldInputs → PlaceProperties → Val.BoxEstimates → PointPrerequisites → FrameFacts
  core : FunctionFieldInputs → PlaceProperties → PointPrerequisites → FrameFacts → TangentFrame.Core
  term : NormMeanDegreeAxioms → GluingAndGenusBound.AlgebraicValuationExtension → Val.BoxEstimates → PlaceProperties → CurveModuli.Dual → HasDefinableGraph.BoxEstimates
  extendByZero8 : FunctionFieldInputs → GluingAndGenusBound.FrameDifferentOrder → Val.BoxEstimates → HasBoundedFibers.BoxEstimates
  data : GaloisBasis → DimensionFormula2 → Val.BoxEstimates → PlaceProperties → HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → LocalData → DifferentialFormCriterion → UniformAuxiliaryEstimates ∧ RelativeAuxiliaryFrameExistence
  preperiodic_and_relative_volume_of_core : PlaceProperties → PointPrerequisites → TangentFrame.MainInputs2 → TangentFrame.Core → ChartDerivationReduction →
    (UniformAuxiliaryEstimates → UniformPlaneHeightEstimate) ∧ (RelativeAuxiliaryFrameExistence → RelativeVolumeBound)

theorem MainInputs.additionLawsExistIff (g : MainInputs) (k : GaloisBasis) : Val.BoxEstimates := g.val k.saturated_of_lift_base k.pairing k.tail4 k.compat11

theorem MainInputs.differentialFormCriterion_holds (g : MainInputs) (k : GaloisBasis) (s : hasBasicBound.logDifferentialDependence) : DifferentialFormCriterion :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.leadingDivisorData k g.bogomolov_miyaoka_yau_ineq).1 (g.leadingDivisorData k g.bogomolov_miyaoka_yau_ineq).2

theorem chain_of_normal (g : MainInputs) (a : ArithmeticAssemblyInputs) (k : GaloisBasis) (n : DimensionFormula2) (u : CurveModuli.Dual) (s : hasBasicBound.logDifferentialDependence)
    (d : ChartDerivationReduction) : UniformPlaneHeightEstimate ∧ RelativeVolumeBound :=
  have v := g.additionLawsExistIff k
  have m := a.placeData2 a.place
  have c := a.valuationData3 k.saturated_of_lift_base a.place v m
  have r := a.data k n v a.place (a.term k.degreeSub k.tail4 v a.place u) (a.extendByZero8 k.saturated_of_lift_base k.compat11 v)
    (g.cert (Loc.jump_iterate_property k (g.line k) v)) (g.differentialFormCriterion_holds k s)
  have e := a.preperiodic_and_relative_volume_of_core a.place m c.form (a.core k.saturated_of_lift_base a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory
