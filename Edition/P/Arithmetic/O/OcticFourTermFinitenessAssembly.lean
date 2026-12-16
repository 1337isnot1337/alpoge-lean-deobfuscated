/- Reading edition
Defines finiteness of primitive solutions to odd-coefficient four-term octic equations and
the valuative, derivation and boundary properties involved, then assembles these reduction
steps into the finiteness statement.
-/

import P.Arithmetic.O.OcticPairingAndValuationBounds
import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section
namespace ArithmeticCore.OcticBounds
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

def OddOcticFourTermFiniteness : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def EighthPowerSumFiniteness : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def HasNonconstantReduction : Prop := ∃ i j, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a ∧ ∀ c : K, ¬ S.projectedUnitValuation (a j / a i - algebraMap K F c) < 1
def IsGlobalPrimaryBound : Prop := X ≠ 0 ∧ secondaryOrder X = 0 ∧ selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := IsGlobalPrimaryBound S a ζ X ∧ selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ = X ^ 2 ∧ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ ≤ S.projectedUnitValuation 2 * X ∧
  ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ secondaryOrder X = 0 ∧ ValuationAdmissibility D S.projectedUnitValuation S.δ0 a X ∧ ∀ d, ValuationAdmissibility D (S.w d) (S.δ d) a X
def HasCommonMinorBoundAndLamApprox (L : Γ) : Prop := pairNormalizedMinorBound D S.projectedUnitValuation a = L ∧ (∀ d, pairNormalizedMinorBound D (S.w d) a = L) ∧
  (S.projectedUnitValuation (a 0) = S.projectedUnitValuation (a 1) → S.projectedUnitValuation (a 2) = S.projectedUnitValuation (a 3) →
    ∃ κ : K, S.projectedUnitValuation (lam D a - algebraMap K F κ) < S.projectedUnitValuation (algebraMap K F κ))
def IsContractedDirection (d : S.Dir) : Prop := LocalConfiguration (S.w d) a ∧ secondaryOrder (firstPairMaxRatio (S.w d) a) < 0
def HasBalancedPairMaxima (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, IsGeometricValuation K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = maxCoordValuation u a
end

def ForAllDyadicData (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    DirectionalValuationSystem 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → NondegenerateSolution D a → P S a (algebraMap K F z) X

def DyadicOcticApproximationBounds : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → IsApproximateDerivation2 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordValuation w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def SelectionNondegeneracy : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ _ => selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ ≠ 0 ∧ ∀ d,
  selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ ≠ 0 ∧ size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ) ∧
  ∀ i, (∃ s, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i, s))) → ∃ s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → IsApproximateDerivation2 2 w δ →
  ζ ^ 8 = -1 → NondegenerateSolution D a → ∀ q, NondegenerateSolution D (selectedColumn a ζ q) ∧ (IsAdmissibleBlock D w δ (selectedColumn a ζ q) →
    selectedPrimaryBoundSquared D w δ a ζ = primaryBoundSquared D w δ (selectedColumn a ζ q) ∧ selectedSecondaryBound D w δ a ζ = secondaryBound D w δ (selectedColumn a ζ q) ∧
    ∀ q', IsAdmissibleBlock D w δ (selectedColumn a ζ q') → q'.1 = q.1)
def UniformTopDimension : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ X => IsGlobalPrimaryBound S a ζ X → ∀ d,
  size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a ζ) (S.projectedUnitValuation 2 * X)) = size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ) (S.projectedUnitValuation 2 * X))
def TopDominanceRigidity : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ X => IsGlobalPrimaryBound S a ζ X → S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ →
  (∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a ζ ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ) →
  ¬ HasNonconstantReduction S a ∧ ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a ζ = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ
def BoundaryValuationNonneg : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, octicBaseSet D a ⊆ B → S.HasStableIntegralSubalgebra B d →
  0 ≤ secondaryOrder (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ secondaryOrder (selectedSecondaryBound D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ octicBaseSet D a, secondaryOrder (S.w d g) = 0
def BoxIntegrality : Prop := ForAllDyadicData fun {K _} _ _ _ {D} S a ζ _ => HasBalancedPairMaxima K a → ∀ d n, 0 ≤ n →
  S.hasCompatibleOrderValuation (pairing_radical_bound D (S.δ d) a ζ) n d → 0 ≤ secondaryOrder (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ secondaryOrder (selectedSecondaryBound D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ secondaryOrder (normalizedBracketSup D (S.w d) a) ∧ ∀ q, secondaryOrder (firstPairMaxRatio (S.w d) (selectedColumn a ζ q)) = 0 ∧ 0 ≤ secondaryOrder (normalizedBracketPairMax D (S.w d) (selectedColumn a ζ q)) ∧
    0 ≤ secondaryOrder (normalizedOcticDifference (S.w d) (selectedColumn a ζ q))
def EquivalentValuationsAgree : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → NondegenerateSolution D a →
  (∀ g ∈ pairing_radical_bound D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => selectedPrimaryBoundSquared D v δ a ζ, fun v => selectedSecondaryBound D v δ a ζ, fun v => normalizedBracketSup D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ pairing_radical_bound D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (IsAdmissibleBlock D w δ (selectedColumn a ζ q) ↔ IsAdmissibleBlock D w' δ (selectedColumn a ζ q)) ∧ (LocalConfiguration w (selectedColumn a ζ q) ↔ LocalConfiguration w' (selectedColumn a ζ q)) ∧
    ∀ f ∈ ({fun v => firstPairMaxRatio v (selectedColumn a ζ q), fun v => pairMaxRatio v (selectedColumn a ζ q), fun v => normalizedBracketPairMax D v (selectedColumn a ζ q),
      fun v => normalizedOcticDifference v (selectedColumn a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ boundedLaurentProducts 20 (comparisonList D δ a ζ), f w = w g ∧ f w' = w' g
def SegmentOutputsTransfer : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → IsSelectionBound D S.projectedUnitValuation S.δ0 a ζ X →
  ∀ d, IsSelectionBound D (S.w d) (S.δ d) a ζ X
def FullTransfersToFlat : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates ζ i a) X → Flat S (reorderCoordinates ζ i a) X
def NonFullDichotomy : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates ζ i a) X → ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates ζ i a) X → ¬ HasNonconstantReduction S a ∧
  (∀ d, ¬ ValuationAdmissibility D (S.w d) (S.δ d) (reorderCoordinates ζ i a) X) ∧
  ((∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates ζ i a) * normalizedBracketSup D (S.w d) a)) →
    ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates ζ i a) * normalizedBracketSup D (S.w d) a) = 0)
def CrossPairApproximationBound : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, pairNormalizedMinorBound D (S.w d) a ≤ pairNormalizedMinorBound D S.projectedUnitValuation a) → HasCommonMinorBoundAndLamApprox S a (pairNormalizedMinorBound D S.projectedUnitValuation a)
def FlatApproximationBounds : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → HasCommonMinorBoundAndLamApprox S a L →
  (LocalConfiguration S.projectedUnitValuation a → S.projectedUnitValuation (scaledLambdaSquare D a) < X ∨ ∀ d, S.w d (scaledLambdaSquare D a) = X) ∧
  (X < S.projectedUnitValuation 2 * L ^ 2 → pairMaxRatio S.projectedUnitValuation a = 1 → LocalConfiguration S.projectedUnitValuation a ∧ (HasNonconstantReduction S a → S.projectedUnitValuation (scaledLambdaSquare D a) < X ∧
    (∃ d, firstPairMaxRatio (S.w d) a < 1) ∧ ∃ d, firstPairMaxRatio (S.w d) (swapPairs3 a) < 1))
def FlatNormalizationSwapInvariant : Prop := ForAllDyadicData fun S a _ X => ∀ L, Flat S a X → HasCommonMinorBoundAndLamApprox S a L →
  Flat S (swapPairs3 a) X ∧ HasCommonMinorBoundAndLamApprox S (swapPairs3 a) L
def ContractedFlatCase : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → HasCommonMinorBoundAndLamApprox S a L → firstPairMaxRatio S.projectedUnitValuation a < 1 →
  ¬ LocalConfiguration S.projectedUnitValuation a → LocalConfiguration (S.w d0) a → X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2 ∧
  ((∃ d, IsContractedDirection S a d ∧ S.w d (scaledLambdaSquare D a) = X) ∨
    (∃ d d', d ≠ d' ∧ IsContractedDirection S a d ∧ IsContractedDirection S a d') ∧ ∀ d, secondaryOrder (normalizedOcticDifference (S.w d) a) = 0)
def DirectionalValuationBounds : Prop := ForAllDyadicData fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → HasCommonMinorBoundAndLamApprox S a L →
  X < S.projectedUnitValuation 2 * L ^ 2 → pairMaxRatio S.projectedUnitValuation a = 1 → IsLogDerivativeCompatible S d1 → 0 < secondaryOrder (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → secondaryOrder (S.w d (a 1 / a 3)) = 0) → (∀ d, normalizedBracketPairMax D (S.w d) a ≤ normalizedBracketPairMax D S.projectedUnitValuation a) →
  normalizedOcticDifference S.projectedUnitValuation a ≤ S.projectedUnitValuation 16 ∧ (secondaryOrder (normalizedOcticDifference (S.w d1) a) ≤ 2 * secondaryOrder (S.w d1 (a 1 / a 3)) ∨
    secondaryOrder (normalizedOcticDifference (S.w d2) a) ≤ 2 * secondaryOrder (S.w d1 (a 1 / a 3)))
def QuadrilateralBound : Prop := ForAllDyadicData fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.projectedUnitValuation (A ^ 8 - 1) = S.projectedUnitValuation 8 → (∀ d, d ≠ d1 → 0 ≤ secondaryOrder (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ secondaryOrder (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ secondaryOrder (S.w d2 (A ^ 8 - 1)) → False
def IsOcticSpecialPlace {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := IsGeometricValuation K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def SpecialPlaceSegmentExclusionAndFullBound : Prop := ForAllDyadicData fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → IsOcticSpecialPlace D a u →
  ValuationResidueCompatibility 2 K (pairing_radical_bound D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ IsSelectionBound D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, ValuationAdmissibility D (S.w d) (S.δ d) (reorderCoordinates ζ i a) X → X < S.w d 2 * pairNormalizedMinorBound D (S.w d) (reorderCoordinates ζ i a) ^ 2

def ForallStepGraphs (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → DirectionalValuationSystem 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)),
    z ^ 8 = -1 → NondegenerateSolution D a → HasBalancedPairMaxima K a → octicBaseSet D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def CoreAttainsTopLevel : Prop := ForallStepGraphs fun {_ _} _ _ _ {D _} S a ζ => (∃ x, HasNonconstantReduction (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, selectedPrimaryBoundSquared D (S x).projectedUnitValuation (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def UniformGraphDichotomy : Prop := ForallStepGraphs fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, IsSelectionBound D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (reorderCoordinates ζ i a) X ∧ HasCommonMinorBoundAndLamApprox (S x) (reorderCoordinates ζ i a) L)
def FlatMinorScaleBound : Prop := ForallStepGraphs fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (reorderCoordinates ζ i a) X ∧ HasCommonMinorBoundAndLamApprox (S x) (reorderCoordinates ζ i a) L) →
  ∀ x, (S x).projectedUnitValuation 2 * L ^ 2 ≤ X
def OcticMinorNonvanishingAndPlaceRegularity : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), RegularDerivationWithConstantKernel D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, derivativeBracket D a i j ≠ 0) →
  (∀ i j, i ≠ j → derivativeBracket D a i j ≠ 0) ∧ HasBalancedPairMaxima K a ∧ ∀ u, IsGeometricValuation K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def RationalFieldDerivationExists : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), IsCurveFunctionField k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), RegularDerivationWithConstantKernel D ∧ IsGeometricValuation k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def NoOcticSpecialPlace2 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), RegularDerivationWithConstantKernel D → HasComplexWithCore 2 D → NondegenerateSolution D a → ¬ IsOcticSpecialPlace D a u

def Hypotheses2 (P : Prop) : Prop := DyadicOcticApproximationBounds → Choice → SelectionNondegeneracy → P
def TopLevelReduction : Prop := SelectionNondegeneracy → UniformTopDimension → TopDominanceRigidity → BoundaryValuationNonneg → BoxIntegrality → EquivalentValuationsAgree → CoreAttainsTopLevel
def SegmentOrFlatReduction : Prop := Choice → SelectionNondegeneracy → BoundaryValuationNonneg → BoxIntegrality → EquivalentValuationsAgree → CoreAttainsTopLevel → SegmentOutputsTransfer → FullTransfersToFlat →
  NonFullDichotomy → CrossPairApproximationBound → UniformGraphDichotomy
def FlatLowerBoundReduction : Prop := Choice → BoundaryValuationNonneg → BoxIntegrality → EquivalentValuationsAgree → CoreAttainsTopLevel → FlatApproximationBounds → FlatNormalizationSwapInvariant → ContractedFlatCase → DirectionalValuationBounds → QuadrilateralBound → FlatMinorScaleBound
def SpecialPlaceExclusionReduction : Prop := OcticMinorNonvanishingAndPlaceRegularity → UniformGraphDichotomy → FlatMinorScaleBound → SpecialPlaceSegmentExclusionAndFullBound → NoOcticSpecialPlace2
def FinitenessReduction : Prop := DiagonalLowGenusModelReduction → PadicFlowAndCoreTransfer → FinitePrincipalDivisorSupport → OcticMinorNonvanishingAndPlaceRegularity → RationalFieldDerivationExists → NoOcticSpecialPlace2 → OddOcticFourTermFiniteness
def TranslationGivesChoice : Prop := DyadicOcticApproximationBounds → Choice
def TranslationGivesSelection : Prop := DyadicOcticApproximationBounds → Choice → SelectionNondegeneracy
def EighthPowerFinitenessFromDescent : Prop := OddOcticFourTermFiniteness → EighthPowerSumFiniteness

theorem odd_octic_finite_of_reductions (e1 : DiagonalLowGenusModelReduction) (e2 : PadicFlowAndCoreTransfer) (hValFactor : FinitePrincipalDivisorSupport) (r : DyadicOcticApproximationBounds) (c : TranslationGivesChoice)
    (t : TranslationGivesSelection) (h1 : Hypotheses2 UniformTopDimension) (h2 : Hypotheses2 TopDominanceRigidity) (h3 : BoundaryValuationNonneg) (h4 : BoxIntegrality) (h5 : EquivalentValuationsAgree)
    (hPowBound44 : Hypotheses2 SegmentOutputsTransfer) (h7 : Hypotheses2 FullTransfersToFlat) (hMulLe33 : Hypotheses2 NonFullDichotomy) (hAtlasLarge : Hypotheses2 CrossPairApproximationBound) (hValEq61 : Hypotheses2 FlatApproximationBounds)
    (hApprox70 : FlatNormalizationSwapInvariant) (hAdmissible82 : Hypotheses2 ContractedFlatCase) (h12 : Hypotheses2 DirectionalValuationBounds) (h13 : QuadrilateralBound) (hThetaPowNe : Hypotheses2 SpecialPlaceSegmentExclusionAndFullBound) (g1 : TopLevelReduction) (g2 : SegmentOrFlatReduction)
    (reduce_last_normalized_ratio_eq_one : FlatLowerBoundReduction) (hWronskian4 : OcticMinorNonvanishingAndPlaceRegularity) (hRationalDeriv : RationalFieldDerivationExists) (hLengthReduction : SpecialPlaceExclusionReduction) (hFiniteness7 : FinitenessReduction) : OddOcticFourTermFiniteness :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  hFiniteness7 e1 e2 hValFactor hWronskian4 hRationalDeriv (hLengthReduction hWronskian4 (g2 c t h3 h4 h5 e (hPowBound44 r c t) (h7 r c t) (hMulLe33 r c t) (hAtlasLarge r c t))
    (reduce_last_normalized_ratio_eq_one c h3 h4 h5 e (hValEq61 r c t) hApprox70 (hAdmissible82 r c t) (h12 r c t) h13) (hThetaPowNe r c t))

end ArithmeticCore.OcticBounds
