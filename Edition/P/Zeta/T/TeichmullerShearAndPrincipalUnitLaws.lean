/- Reading edition
Defines proposition statements for Teichmüller row-shear invariance and principal-unit
diagonal reduction of frame transport maps over Witt vector rings under filtration
approximation and symmetry hypotheses.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction

def TeichmullerShearBaseOfTransport : Prop := ControlledLimitLaws → FrameLeftInvarianceOfBaseInvariance → TeichmullerDiagonalBaseOfTransport → ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ =>
  frameTransport ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : PrimeCoordinates.PrimeFieldClosure p), α ≠ γ → Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittRing2 p)).updateRow α
      (Pi.single α (1 : WittRing2 p) + ((p : WittRing2 p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : WittRing2 p) : σ → WittRing2 p)))
      a = ζ E a

def PrincipalDiagonalBaseOfTeichmullerShears : Prop := ControlledLimitLaws → FrameLinearityOfTransport → SubframeRestrictionOfTransport → FrameGramFormulaOfTransport → FrameLeftInvarianceOfBaseInvariance → TeichmullerDiagonalBaseOfTransport → TeichmullerShearBaseOfTransport →
  ForAdmissibleFrameCombinations fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → WittRing2 p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : WittRing2 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
