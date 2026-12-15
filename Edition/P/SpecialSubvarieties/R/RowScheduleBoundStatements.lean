/- Reading edition
Defines row schedule quantities from various hypotheses and propositions asserting these
quantities are bounded by explicit Ackermann-type iterates under compatibility
assumptions.
-/

import P.Shimura.R.ReductionStepStatements
import P.SpecialPoints.A.AckermannTowerComparisons

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.R
open PureShimura2 PureShimura2.H PureShimuraBounds2 PureShimuraBounds2.Setup6
open PureShimuraBounds2.H (hzPrimeBound BoundedInputData thetaLevelConst)
variable (S : Scheme2) (D : Datum2)
def baseRowSchedule := rowSchedule fun h : MixedShimura3.StabilizerSubspaceBound => h D
def blockDecompositionConst (c₀ : ℕ) (d : Type) [Fintype d] := rowSchedule fun h : MixedShimura3.R.FinitenessStatement2 => h D c₀ d
def NonsplitPlaceCountStatement := rowSchedule fun h : MixedShimura3.SmallOrValuationBound S => h D
variable {D} (C : D.ThetaFamilyData) (ζ : ℂ)
def pointRepresentationConst (m n : ℕ) := rowSchedule fun h : MixedShimura3.R.CanonicalHeights2 ∧ zFamily C ζ ∧ H.kernelLevelBound C => h.1 D C ζ h.2.1 m n h.2.2
def torsionLevelConst (m₀ m c₁ : ℕ) := rowSchedule fun h : MixedShimura3.R.SchemeClassFromZeroBound ∧ zFamily C ζ ∧ H.kernelLevelBound C ∧ H.HasSmallPrimeLevelStructure C ζ m₀ ∧ PowerValuesCommuteWithCells C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def boolRowSchedule (t : Bool) (m₀ : ℕ) := witnessRelation fun h : MixedShimura3.R.ResidueSubspaceFamily t ∧ zFamily C ζ => h.1 D C ζ h.2 m₀
def EffectiveDomainAndChartBounds : Prop := ∀ D R c₀ (d : Type) [Fintype d], hzPrimeBound D R → c₀ ≤ R → ∃ c ≤ A 200 R, blockDecompositionConst D c₀ d c
def BoundedPointsAndRepresentations : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ R m n, BoundedInputData R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, pointRepresentationConst C ζ m n c
def BoundedTorsionLevels : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ R m₀ m c₁, BoundedInputData R C ζ → PowerValuesCommuteWithCells C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, thetaLevelConst C ζ m₀ c) →
  ∃ c ≤ A 320 R, torsionLevelConst C ζ m₀ m c₁ c
def BoundedBranch (t : Bool) : Prop := ForAllLevels fun _ C ζ => ∀ m₀ R, EffectiveResidueSeparation.BoundedInputData C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ boolRowSchedule C ζ t m₀ m c
def SpecialRowScheduleBound : Prop := ∀ (S : Scheme2) D ζ R m₀, BoundedInputData R (S.C D) ζ → PowerValuesCommuteWithCells (S.C D) → m₀ ≤ R → (∃ c ≤ R, thetaLevelConst (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, NonsplitPlaceCountStatement S D c
end ShimuraComponentBounds.R
