/- Reading edition
Defines the filtration identity relating a Witt orbit line to a scaled orbit point and
characterizes generators swapping two basis coordinates.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : EquivariantGaussianEmbedding m Ω κ}

def lineLawHolds (O : WittOrbitPoints X) (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | compatibleAt 1 0 N} y ∧
    (y ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (spanSingleton (basisVector 0)) = O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (spanSingleton (basisVector 0))

def IsSwapGenerator (g : LinearGroup p m) (i : ℕ) : Prop := ∀ l, g.1 (basisVector l) = basisVector (Equiv.swap 0 i l)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
