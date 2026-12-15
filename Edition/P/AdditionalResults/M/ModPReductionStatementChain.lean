/- Reading edition
Defines statements about lead outputs of a semilinear operator after reduction modulo p, a
stabilization property for chains, a spanning property for reductions, and implications
linking them.
-/

import P.AdditionalResults.D.DifferentialAuxiliaryStatements
import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts

set_option autoImplicit false
noncomputable section
namespace DifferentialHeightBounds
open IntermediateField GT BoundContext Submodule Set Filter UniformBounds2 Classical Pointwise
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
def CertificateLeadOutput : Prop := ForAllPrimeFrameData fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, DerivativeCertificate Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → CartierImageCondition p y C (SubFamily Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (SubFamily Ω (D <| .inr ·) x θ a 1)
def CartierProductStatement : Prop := ForAllPrimeFrameData fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, CartierImageCondition p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', IsCartierOperator2 p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def AuxiliaryExistenceReduction : Prop := ReductionPreservesFrame → ProductValuationBound → ExistsDerivativeCertificate → CertificateSubfamilyBounds → CertificateLeadOutput → CartierProductStatement → ExistsNonzeroTensorAuxiliary
def OperatorChainStabilizes : Prop := ForAllPrimeFrameData fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → ImportedChain (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, IsRightInvertible p y C (W ^ (J - i) * K i) F
def ReductionSpanningProperty : Prop := ForAllTranscendenceSetups Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, LaurentPoly Ω y D s w a b V → ∀ W : ValuationFamily Qbar, IntegralChangeOfBasis W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in primesAtTop, p % m = 1 → ∃ h ∈ F p, residueImage2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, residueImage2 (W R p) g = residueImage2 _ h * residueImage2 _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι => ∃ M : Submodule Qbar L, M.FG ∧
    (∀ g ∈ M, IsDerivationBounded Qbar t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in primesAtTop, p % m = 1 → ∀ [Corresponds (W Ω p) (W L p)] (T : Submodule (upperThreshold (W Ω p)) (upperThreshold (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = residueImage2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ residueImage2 (W L p) '' M}
def ReductionSpanningFromInputs : Prop := ProductValuationBound → IdealPowerBoundStatement → ExistsBoundedDerivationChain → OperatorChainStabilizes → ReductionSpanningProperty
def IndependentBasisFromReduction : Prop := ReductionSpanningProperty → ExistsIndependentAuxiliaryBasis
end DifferentialHeightBounds
