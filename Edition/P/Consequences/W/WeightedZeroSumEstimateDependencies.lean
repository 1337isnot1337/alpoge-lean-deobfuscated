/- Reading edition
Defines the intermediate estimates and implications linking weighted cuts, valuation
comparisons, subsum fibers and size ranges to an explicit uniform bound for weighted zero
sums.
-/

module
public import P.Consequences.W.WeightedZeroSumsAndValuationData

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Finset Fintype

def WeightNormalizationAndRestriction : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, IsNormalizedWeightFamily A b → productWeightSum b Z ≤ L) → WeightedTupleBound A Z L) ∧
  (WeightedTupleBound A Z L → 0 ≤ L → ∀ b, IsNormalizedWeightFamily A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → productWeightSum b Z ≤ L * √(totalMass b Y) ^ #I)

def PairBoundAndMinimum : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  UniformCoordinateBounds 2 A 1 ∧ ∀ n, ∃ M, UniformCoordinateBounds n A M ∧ ∀ M', UniformCoordinateBounds n A M' → M ≤ M'

def FiberSquareSumBound : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  UniformCoordinateBounds (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, weightedFiberSum A b s ^ 2 ≤ M * ∏ i, mass2 (b i) A

def SubsumFiberBound : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → UniformCoordinateBounds (2 * l) A M → UniformCoordinateBounds (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → IsZeroSumFamily A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      WeightedTupleBound A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → WeightedTupleBound A Z √(M₀ * M))

open Classical in
def WeightedCutAveraging : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - weightedCutDistance ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def SmallBallQuarterBound : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, weightedCutDistance ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with weightedCutDistance ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def PeriodRepresentation : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def ValuationCutRepresentation : Prop := ∀ (K : Type) [Field K] (X : ValuationData K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, weightedCutDistance ω χ u u' = X.size (u / u')

def ZeroSumValuationExtrema : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, valuationOrder2 (X.val p) (z b) ≤ valuationOrder2 (X.val p) (z a)) ∧ ∃ b ≠ a, valuationOrder2 (X.val p) (z a) ≤ valuationOrder2 (X.val p) (z b)

def HasLargeHeight2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.tupleSize z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def ValuationGapPairWitness : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |valuationOrder2 (X.val p) (z a) - valuationOrder2 (X.val p) (z b)| ≤
      2 * localPairScore (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.unitPairEndomorphism (∑ j ∈ τ, z j))

def SparseValuationGapBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | valuationOrder2 (X.val p) (z i) ≠ 0} ≤ 2 → |valuationOrder2 (X.val p) (z a) - valuationOrder2 (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.adjustedLocalPairScore S (∑ j ∈ τ, z j) (z i) p

def TripleSupportOrSubsumScore : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.relativeTupleSize (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.commonSupportWeightOutside S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.weightedPairScore S (∑ j ∈ τ, z j) (z i)

def TripleSupportWeightBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), UniformCoordinateBounds (card ι) A M → IsNormalizedWeightFamily A b → IsZeroSumFamily A Z → 0 < V →
  0 < t → (∀ p ∉ S, totalMass b {u ∈ A | X.size u < 2 * V ∧ valuationOrder2 (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.tupleSize z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.commonSupportWeightOutside S I z) →
    productWeightSum b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * totalMass b (X.sizeWindow A r V)

def SubsumScoreWeightBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.CoordinateBoundHypotheses A l q B M M₀ → card ι = 2 * l → IsNormalizedWeightFamily A b →
  IsZeroSumFamily A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, NoVanishingSubsum2 l z ∧ V ≤ X.tupleSize z ∧ X.tupleSize z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.weightedPairScore S (∑ j ∈ τ, z j) (z i)) →
    productWeightSum b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * totalMass b (X.sizeWindow A r V)

def SizeRangeWeightBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.CoordinateBoundHypotheses A l q B M M₀ → card ι = 2 * l →
  AdmissibleParameters (2 * l) ρ r t q → IsNormalizedWeightFamily A b → IsZeroSumFamily A Z → 1 ≤ V →
  (∀ z ∈ Z, NoVanishingSubsum2 l z ∧ V ≤ X.tupleSize z ∧ X.tupleSize z < 2 * V ∧ V ≤ ρ * X.relativeTupleSize (z i₀) z) →
    productWeightSum b Z ≤ massErrorBound (2 * l) r t B M M₀ * totalMass b (X.sizeWindow A r V)

def RelativeSizeWeightBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.CoordinateBoundHypotheses A l q B M M₀ → card ι = 2 * l →
  AdmissibleParameters (2 * l) ρ r t q → IsNormalizedWeightFamily A b → IsZeroSumFamily A Z →
  (∀ z ∈ Z, NoVanishingSubsum2 l z ∧ 2 * X.tupleSize z ≤ ρ * (1 + X.relativeTupleSize (z i₀) z)) →
    productWeightSum b Z ≤ √(B * M₀ * M) + massErrorBound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def TranslatedSizeWeightBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : ValuationData K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.CoordinateBoundHypotheses A l q B M M₀ → card ι = 2 * l →
  AdmissibleParameters (2 * l) ρ r t q → IsNormalizedWeightFamily A b → IsZeroSumFamily A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, NoVanishingSubsum2 l z ∧ 2 * X.relativeTupleSize o z ≤ ρ * (1 + X.relativeTupleSize (z i₀) z)) →
    productWeightSum b Z ≤ √(B * M₀ * M) + massErrorBound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def ExplicitParameterEstimates : Prop := ∀ n : ℕ, 4 ≤ n → AdmissibleParameters n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def UniformBoundImprovement : Prop := ∀ (K : Type) [Field K] (X : ValuationData K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.CoordinateBoundHypotheses A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → UniformCoordinateBounds (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def UniformCoordinateBoundsOfValuationBounds : Prop := ∀ (K : Type) [Field K] (X : ValuationData K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.UniformCountingBounds2 (2 ^ (120 * l)) B → UniformCoordinateBounds (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def SubsumBoundFromFiberSquares : Prop := FiberSquareSumBound → SubsumFiberBound
def QuarterBoundFromCutAveraging : Prop := WeightedCutAveraging → SmallBallQuarterBound
def LargeCoordinatesFromExtrema : Prop := ZeroSumValuationExtrema → HasLargeHeight2
def SparseGapFromExtrema : Prop := ZeroSumValuationExtrema → SparseValuationGapBound
def SupportDichotomyFromGapBounds : Prop := ValuationGapPairWitness → SparseValuationGapBound → TripleSupportOrSubsumScore
def TripleBoundFromRestriction : Prop := WeightNormalizationAndRestriction → TripleSupportWeightBound
def ScoreBoundFromSubsumFibers : Prop := WeightNormalizationAndRestriction → SubsumFiberBound → HasLargeHeight2 → SubsumScoreWeightBound
def RangeBoundFromDichotomy : Prop := TripleSupportOrSubsumScore → TripleSupportWeightBound → SubsumScoreWeightBound → SizeRangeWeightBound
def RelativeBoundFromRanges : Prop := WeightNormalizationAndRestriction → SubsumFiberBound → SizeRangeWeightBound → RelativeSizeWeightBound
def TranslatedBoundFromRelativeBound : Prop := RelativeSizeWeightBound → TranslatedSizeWeightBound
def ImprovementFromCutEstimates : Prop := WeightNormalizationAndRestriction → SubsumFiberBound → SmallBallQuarterBound → PeriodRepresentation → ValuationCutRepresentation → ExplicitParameterEstimates → TranslatedSizeWeightBound → UniformBoundImprovement
def UniformBoundFromImprovement : Prop := PairBoundAndMinimum → UniformBoundImprovement → UniformCoordinateBoundsOfValuationBounds

end ArithmeticResults.TorusEigenfunctions
