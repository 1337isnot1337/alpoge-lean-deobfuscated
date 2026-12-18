/- Reading edition
Defines a coordinate hyperplane filtration formula with singleton support and a condition
transporting column torus compatibility under equivariant renaming.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def CoordinateFiltrationRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
    S.extendedRep (identityIndicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l) =
        S.co (identityIndicatorWeight U) lam (m + 1) (coordForm ι (basisVector l : LevelVector p m)) ⊞₂ lam • PrimeCoordinates.indexElement W {pairIndex p m ι l} ∧
      PrimeCoordinates.SupportedOn {pairIndex p m ι l} (S.extendedRep (identityIndicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l))

def ColumnTorusRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (ξ : WittFrameCombination W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (l : A) (N : GradingRep W.M) (h : finiteRenamingGroup),
    Uniform2 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => rename2 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (ResidueClosureWittVectors p)) a, IsFrame2 w →
      h • ξ Z w a = ξ (fun α => rename2 h (Z α)) w a) →
    ColumnTorusCompatibility ζ ξ Z l N → ColumnTorusCompatibility ζ ξ (fun α => rename2 h (Z α)) l (GradingRep.map (W.hActDim h) N)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
