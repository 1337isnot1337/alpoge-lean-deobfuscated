/- Reading edition
States propositions on chart existence, constant associates, finite log norm sums, local
norm contributions and their splitting across places. Covers transcendence bases after
compositum, common compositum places, multiplier ideal counts and log-lattice
factorization.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def ExistsChartFromTranscBasis : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  IsSmoothPlace2 L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, IsSmoothFrameAbove w O T

def ExistsConstantAssociate : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), IsSmoothPlace2 L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def FinLogNormSumBound : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : ImportedTopFormModel L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.finLogNorm2 w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.finLogNormSum2

def localNormContribution {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * placeOrder2 w (Ideal.absNorm w.asIdeal : L) /
    placeOrder2 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def AbsNormSplitsOverPlaces : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ selectionMatrix : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, IsAbovePlace2 w (selectionMatrix w)) ∧
    (Function.support fun w => localNormContribution w (selectionMatrix w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, localNormContribution w (selectionMatrix w) I

def TranscBasisAfterCompositum : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    IsCompositum2 (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def CommonCompositumWithPlaces : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  IsCompositum2 (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  IsAbovePlace2 w w₁ → IsAbovePlace2 w w₃ →
  ∃ (L₄ Omega2 : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field Omega2)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ Omega2) (_ : Algebra K Omega2) (_ : Algebra K₁ Omega2) (_ : Algebra K₃ Omega2) (_ : Algebra L₁ Omega2)
    (_ : Algebra L₃ Omega2)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ Omega2) (_ : IsScalarTower L₁ K₁ Omega2) (_ : IsScalarTower K K₁ Omega2)
    (_ : IsScalarTower L₃ L₄ Omega2) (_ : IsScalarTower L₃ K₃ Omega2) (_ : IsScalarTower K K₃ Omega2)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    IsAbovePlace2 w₁ w₄ ∧ IsAbovePlace2 w₃ w₄ ∧
    IsCompositum2 (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ Omega2) (algebraMap K Omega2) ∧
    IsCompositum2 (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ Omega2) (algebraMap K₁ Omega2)

def MultiplierIdealCountBound : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = smoothMultipliers2 L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, IsSmoothPlace2 L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → RegularOn2 L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ placeOrder2 w c

def LogLatticeFormFactor : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), InLogLattice2 O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
