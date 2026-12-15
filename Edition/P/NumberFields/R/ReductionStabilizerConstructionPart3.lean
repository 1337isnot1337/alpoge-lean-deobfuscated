/- Reading edition
Combines pointwise model properties with reindexing estimates to establish both components
of the reduction stabilizer assertion.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

theorem shear_transfer_laws : stabilizerLawsReduction := by
  intro hBaseInput hAuxInput A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hBaseInput K.S P (shearedCoordinateRows K dep z) E hP (((hAuxInput K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.upper_companion P).act.hom h).app Unit ((K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E).step b) =
      (K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E).step b
    rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.upper_companion P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleModel.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.upper_companion P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleModel.Hom.app_inf, ihx, ihy]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
