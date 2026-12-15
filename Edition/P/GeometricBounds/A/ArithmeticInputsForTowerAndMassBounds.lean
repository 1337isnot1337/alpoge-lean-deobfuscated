/- Reading edition
Assembles separate arithmetic input packages for tower and mass estimates from Laurent
series, filtration differentials, power conditions and point evaluation properties.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

namespace ArithmeticCore.MilnorWood2.StepBounds

theorem AuxiliaryEstimates6.assemble_field_arithmetic_inputs (s : LaurentBasics.AuxiliaryParameterEstimates) (e : FiltrationDifferentials.FieldArithmeticInputs) (b : Genus2.PowerConditionProperties) (p : PointEvaluationProperties2) : AuxiliaryEstimates6.FieldArithmeticInputs :=
  ⟨e.coordinateData3, e.coordinates3, e.equationData, e.equations2,
    s.leadingTerms e.coordinateData3 e.coordinates3 e.equationData e.equations2 e.lattice (s.leading e.equationData e.equations2),
    e.familySpan, s.selection5, e.coordinateEquations, s.coordinateRelations e.coordinates3 e.equations2 e.coordinateEquations, s.avoid,
    s.nondegeneracy e.coordinateData3 e.coordinates3 e.equationData s.avoid s.degenerate,
    s.exists_dualising_not_nodal e.coordinateData3 e.coordinates3 e.equations2 e.coordinateEquations s.coordinateSetup
      (s.frames e.coordinateData3 e.coordinates3 e.equationData e.equations2 e.leadingCoefficients e.family), b, p⟩

theorem Size2.assemble_field_arithmetic_inputs (s : FiltrationDifferentials.AuxiliaryParameterEstimates) (l : BoxEstimates) (x : L2ExtensionFromSlice) (e : FiltrationDifferentials.FieldArithmeticInputs) (b : Genus2.PowerConditionProperties)
    (p : PointEvaluationProperties2) : Size2.FieldArithmeticInputs := by
  have form := s.formNormalization2 e
  have dual := s.weightCount e (s.dualInput2 e)
  have finite := s.weightGrowth l e dual (s.card_weightLevel_sqrt_growth e)
  exact ⟨e, form, s.jointEstimate l e form dual finite (s.auxBound15 l e), s.dualEstimates l e form dual, s.heightInput6 e form,
    s.localEstimate l (s.localData10 l x) (s.levelData l) (s.tensorEstimate l (s.tensor l)), s.positive l,
    s.towerInput4 l e form dual (s.levelData l) (s.levelData6 l e form finite) (s.fiberData2 l), b, p⟩

end ArithmeticCore.MilnorWood2.StepBounds
