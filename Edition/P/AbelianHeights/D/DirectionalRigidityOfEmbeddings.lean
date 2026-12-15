/- Reading edition
States that an embedding valuation-close to a Gauss-independent one cannot itself be
Gauss-independent, and that valuative convergence of embedding sequences on generators
extends to the whole field.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.ContractingTranslationDependence
open Dual IntermediateField Filter
open scoped NNReal

def NearbyEmbeddingNotGauss : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Ω] (s : FinitePlace5)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[AlgebraicNumbers3] Ω) (g : ℕ) (t : Fin g → F), IsFiniteTranscendenceBasis2 AlgebraicNumbers3 t →
  IsGaussValuation s.v η t → segmentPoint w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬isGaussUnitVia a w₀ ![a' f]

def ApproxOnGeneratorsExtends : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra AlgebraicNumbers3 Φ] [Algebra AlgebraicNumbers3 Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[AlgebraicNumbers3] Ψ) (S : Set Φ), (∀ n, segmentPoint W (l n) = w) →
  (∀ n, segmentPoint W (l' n) = w) → adjoin AlgebraicNumbers3 S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end ArithmeticCore.AbelianHeights2.Semistable2.ContractingTranslationDependence
