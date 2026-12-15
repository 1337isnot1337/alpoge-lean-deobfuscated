/- Reading edition
Defines the propositions stating that frame transport, given limit laws, implies
linearity, Gram formulas, row restriction, Gaussian limits, left invariance, Teichmüller
and principal-unit diagonal triviality, and shift laws.
-/

module

public import P.Zeta.F.FrameCombinationLawDefinitions
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def FrameLinearityOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ → FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ

def FrameGramFormulaOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun _ ξ κ => frameTransport ξ → FrameGramFormula ξ κ

def SubframeRestrictionOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ → SubframeRestriction ξ

def GaussianLimitsOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ → GaussianLimits ξ

def FrameLeftInvarianceOfBaseInvariance : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittRing2 p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)),
      Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ξ Z (M * w) a = ξ Z w a

def TeichmullerDiagonalBaseOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ),
    Uniform2 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)) a = ζ E a

def PrincipalDiagonalBaseOfTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → WittRing2 p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : WittRing2 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def UnitRowScalingOfDiagonalBase : Prop := ControlledLimitLaws → FrameLeftInvarianceOfBaseInvariance → TeichmullerDiagonalBaseOfTransport → PrincipalDiagonalBaseOfTransport →
  ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ → UnitRowScalingInvariance ξ

def ShearBaseOfUnitRowScaling : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ → UnitRowScalingInvariance ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : WittRing2 p), α ≠ γ →
    Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittRing2 p)).updateRow α (Pi.single α (1 : WittRing2 p) + ((p : WittRing2 p) ^ i * χ) • (Pi.single γ (1 : WittRing2 p) : σ → WittRing2 p))) a = ζ E a

def FrameRowShearOfShearBase : Prop := ControlledLimitLaws → FrameLeftInvarianceOfBaseInvariance → ShearBaseOfUnitRowScaling → ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ → UnitRowScalingInvariance ξ →
  FrameRowShearInvariance ξ

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
