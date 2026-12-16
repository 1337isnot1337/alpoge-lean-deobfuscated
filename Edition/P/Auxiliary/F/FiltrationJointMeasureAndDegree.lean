/- Reading edition
Upper quadrant masses equal the valuations of intersections of filtration steps.
For (x, x), translate x by the negative first moment of the first marginal.
-/

module

public import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.F.FiltrationSliceAndJointMeasures

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
theorem exists_joint_measure (x y : Filtration2 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := Filtration5.exists_joint_measure x y
def jointMeasure (x y : Filtration2 L) : Measure (ℝ × ℝ) := (exists_joint_measure x y).choose
def marginalMeasure (x : Filtration2 L) : Measure ℝ := (jointMeasure x x).map Prod.fst
def firstMoment (x : Filtration2 L) : ℝ := ∫ a, a ∂x.marginalMeasure
def integratedDegree (deg : L → ℝ) (x : Filtration2 L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end Filtration2
def Filtration2.centerByFirstMoment {L : Type*} [CompleteValuedLattice L] (y : Filtration2 L) : Filtration2 L := y.translate2 (-y.firstMoment)

end AuxiliaryTheory
