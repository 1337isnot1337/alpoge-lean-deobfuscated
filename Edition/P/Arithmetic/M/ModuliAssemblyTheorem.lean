/- Reading edition
Combines all assumed implication steps on scalar extension, derivations, rigid constants
and plane curves to conclude the coordinate bound, the moduli field bound and existence of
generic curves.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

namespace ArithmeticCore.ValuedFunctionFields.curve2

theorem main_of_components3 (d : ChartDerivationReduction2) (h2 : CurveBaseChangeReduction) (a1 : ScalarExtensionBasicsStep) (a2 : FrameExtensionStep) (a3 : FlatnessTransportStep) (hFinalStep11 : DerivationDescentStep)
    (h4 : TransferabilityStep) (h5 : ConstantsRigidityStep)
    (hFiniteField : FiniteFieldModelImplication) (h7 : RigidConstantsTransportStep) (hExpSeries : ExponentialSeriesStep) (hShear4 : FlatAnnihilatorImplication) (hIndepDeriv2 : IndependentDerivationsStep) (hFiberSquare : FiberSquareSumStep) (h12 : TrivialAutomorphismStep)
    (h13 : ValuationDominationStep) (hModelTransport : AutomorphismActionReduction) (hCoordBounds4 : UniformCoordinateBoundsReduction) (s : IntermediateFieldStep) (hModuliBound : ModuliFieldBoundStep) (hChebyshev : ChebyshevCurveStep)
    (hSpecLift : SpecializationLiftStep) (hPlanePresent : PlaneModelExistenceReduction) (h21 : PlaneGenusStep) (hGenusDegen : GenusDegenerationStep) (h23 : NondegenerateFrameStep)
    (hRigidCurves : RigidCurvesStep) (hRigidUnique : RigidConstantsUniqueStep) (hInfiniteOrbit : InfiniteOrbitStep) (hGenericCurves : GenericCurvesStep) (c : FunctionFieldInputs)
    (p : DerivationLiftProperty) : (Core → IntegralityCriterion) ∧ ModuliFieldBound ∧ GenericCurvesExist :=
  have e : ScalarExtensionPackage := ⟨a1 c, a2 c (a1 c), a3 c (a1 c) (a2 c (a1 c)), hFinalStep11 c d (a1 c)⟩
  ⟨fun k => hCoordBounds4 c p k (h2 c) e (h4 c e) (h7 e) (hShear4 c hExpSeries) (hIndepDeriv2 d) (hFiberSquare c p) (h12 c p) (h13 (h5 c d e) (hFiniteField c))
      (hModelTransport c (hFiniteField c)), hModuliBound c p d (hFiniteField c) (h7 e) (hShear4 c hExpSeries) s,
    hGenericCurves (h5 c d e) (hRigidCurves c p d (hFiberSquare c p) (h23 c p d (hGenusDegen hChebyshev hSpecLift (hPlanePresent c) (h21 c) s))) (hRigidUnique c p d e (hFiberSquare c p)) (hInfiniteOrbit c)⟩

end ArithmeticCore.ValuedFunctionFields.curve2
