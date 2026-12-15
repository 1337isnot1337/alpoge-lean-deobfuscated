/- Reading edition
Defines reductions from paired witnesses to saturation and exact interpolation bounds,
including witness addition and constant lifts for equal paired weights.
-/

import P.NumberFields.R.RowInterpolationAndSaturationWitnessesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def RowGramBoundOfExactInputs : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ExactRowInterpolationGramBound ξ κ → rowInterpolationGramBound ξ κ

def ExactRowBoundOfWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ExactRowWitnessExistence ξ κ → ExactRowInterpolationGramBound ξ κ

def UnrestrictedSaturationAdditivity : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    SaturatedRowWitness ξ κ Z w top bot N s a b₁ c₁ → SaturatedRowWitness ξ κ Z w top bot N s a b₂ c₂ →
    SaturatedRowWitness ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def SaturationOfEqualPairedWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a b : σ × Fin n → ℝ≥0), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SaturatedRowWitness ξ κ Z w top bot N s a b (LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) (ξ Z w b))

open Classical in
def SaturatedPairRestrictionLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    GenericFiberPairingData ξ κ Z w (top β) (bot β) (restrictPairWeights (top β) (bot β) a)
      (insert ((s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p)) (Finset.univ.image fun v => ((N v : ResidueClosureWittVectors p).coeff 0 : PrimeCoordinates.PrimeFieldClosure p))) c →
    SaturatedRowWitness ξ κ Z w top bot N s a (restrictPairWeights (top β) (bot β) a) c

def PairWitnessOfBlockTorus : Prop := FiltrationApproximationLaws → AuxiliaryEstimates.TeichmullerWordCongruence →
  ForAllAdmissibleFrameData fun {p} _ _ {_} {n} ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ → blockTorusApproximation ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (PrimeCoordinates.PrimeFieldClosure p)), α ≠ γ →
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      InterlacingTails (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, GenericFiberPairingData ξ κ Z w α γ e F c

def RowGramBoundOfPairSupportReduction : Prop := RowGramBoundOfExactInputs → ExactRowBoundOfWitness → UnrestrictedSaturationAdditivity → SaturationOfEqualPairedWeights → SaturatedPairRestrictionLaw →
  PairWitnessOfBlockTorus → AuxiliaryEstimates.TeichmullerWordCongruence → RowGramBoundOfBlockTorus

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
