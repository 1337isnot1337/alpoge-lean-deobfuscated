/- Reading edition
States hypotheses for the box argument, namely defect bounds for joins and meets of
subspaces, a lower bound on step degrees by D, and a labeled graded family condition at
the base.
-/

import P.NumberFields.B.BoxEstimateLawsForHeightFiltrationsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def BoxDefectLowerBound : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    logWeightedSumBound (fun ℓ => A.B.mapVector ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.ImportedBelow (fun P => dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2) (fun ℓ => 8 * R * A.B.mapVector ℓ y z) ∧
    A.ImportedBelow (fun P => pairing2 (A.reduceFiltration P y) (A.reduceFiltration P z) - pairing2 y z) (fun ℓ => 4 * R * A.B.mapVector ℓ y z)

def SubspaceDefectBounds : Prop :=
  ∀ (A : LocalExpansionData) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    logWeightedSumBound (fun ℓ => A.B.localJoinDefect ℓ U U') (4 - A.indexWeight U - A.indexWeight U') ∧
    A.indexWeight U + A.indexWeight U' - 4 ≤ A.indexWeight (U ⊔ U') ∧ A.indexWeight U + A.indexWeight U' - 4 ≤ A.indexWeight (U ⊓ U') ∧
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U')) (fun ℓ => A.B.localJoinDefect ℓ U U') ∧
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊓ U')) (A.reduce2 P U ⊓ A.reduce2 P U')) (fun ℓ => A.B.localJoinDefect ℓ U U')

def StepDegreeLowerBound : Prop :=
  ∀ (A : LocalExpansionData) (y : A.M.F) (R : ℕ) (l : ℤ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R → -A.indexWeight (y.step l) ≤ A.D y

def BaseGradedFamilyBound : Prop :=
  ∀ (A : LocalExpansionData) (y : A.A₀.M.F) (R : ℕ), A.A₀.isFiniteBasic y → LocalModels.IsIntegerStep y R → A.AdmissibleData R (A.d₀.D y) (A.B.extendFiltration y)

end ArithmeticCore.NumberFields.BoxEstimates
