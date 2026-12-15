/- Reading edition
States that extended representations of coordinate hyperplanes split as a coordinate
combination plus a scaled index element with single shifted support, and that torus column
compatibility survives renaming-group actions.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.D.DenseEquivariantModelPredicates
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.CoordinateModels.M.MeasurableFunctionalCalculus

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def CoordinateHyperplaneValueAndSupport : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
    S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l) =
        S.co (indicatorWeight U) lam (m + 1) (coordForm ι (basisVector l : LevelVector p m)) ⊞₂ lam • PrimeCoordinates.indexElement W {pairIndex p m ι l} ∧
      PrimeCoordinates.SupportedOn {pairIndex p m ι l} (S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l))

def CompatibleGradingRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (ξ : WittMatrixFiltrationFamily W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (l : A) (N : GradingRep W.M) (h : finiteRenamingGroup),
    Uniform2 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => rename2 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittRing2 p)) a, HasIndependentResidueRows w →
      h • ξ Z w a = ξ (fun α => rename2 h (Z α)) w a) →
    IsCompatibleCoordinateGrading ζ ξ Z l N → IsCompatibleCoordinateGrading ζ ξ (fun α => rename2 h (Z α)) l (GradingRep.map (W.hActDim h) N)

end ZetaTheory.WittFrameConstruction.WittCoordinates2
