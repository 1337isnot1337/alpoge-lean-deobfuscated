/- Reading edition
Defines the line law relating an orbit point to a filtered element via shifted
combinations, and the predicate that a generator swaps basis vectors zero and i.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

def SatisfiesOrbitLineLaw (O : OrbitPoints X) (v : WittCoordinateVector p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | compatibleAt 1 0 N} y ∧
    (y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0)) = O.pt ((p : WittRing2 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (toFamily2 (basisVector 0))

def IsBasisSwap (g : LinearGroup p m) (i : ℕ) : Prop := ∀ l, g.1 (basisVector l) = basisVector (Equiv.swap 0 i l)

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
