/- Reading edition
Defines coordinate permutations, differential expressions, admissibility conditions and
valuation bounds used to select pairings of four coordinates satisfying an eighth-power
equation.
-/

import P.Arithmetic.S.SeventhPowerDifferentialInvariants
import P.Arithmetic.D.DerivationAtlasStructures

noncomputable section
namespace ArithmeticCore.OcticBounds
open Classical ArithmeticCore.ValuationComplexes

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure NondegenerateSolution (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  exists_nondegenerate_index : ∀ i j, i ≠ j → derivativeBracket D a i j ≠ 0

def reorderCoordinates (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def homogeneous_vanish_of_generic (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then swapPairs3 a else a
def kleinFourPermute (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], swapPairs3 a, ![a 3, a 2, a 1, a 0]] k
def octicDifference (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := derivativeBracket D a 3 1 / (a 1 * a 3)
def scaledLambdaSquare (a : Fin 4 → F) : F := lam D a ^ 2 * octicDifference a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def scaledDeletedRowMinor (k : Fin 4) : F := 4 * deletedRowDerivativeMinor D a (δ ∘ a) k
def weightedSymbol : F := octicDifference a * lam D a * symbol D δ (octicDifference a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def firstChartExpression : F := (scaledDeletedRowMinor D δ a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) / a 0 ^ 7
def secondChartExpression : F := (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 +
  derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1 + octicDifference a * a 0 * derivativeBracket D a 1 3)) / a 2 ^ 14

def firstPairMaxRatio : Γ := max (w (a 0)) (w (a 1)) / maxCoordValuation w a
def normalizedOcticDifference : Γ := w (octicDifference a) / maxCoordValuation w a ^ 8
def normalizedFirstMinor : Γ := w (derivativeBracket D a 0 1) / maxCoordValuation w a ^ 2
def normalizedCubicMinor (k : Fin 4) : Γ := w (scaledDeletedRowMinor D δ a k) / maxCoordValuation w a ^ 3
def normalizedCubicMinorSup : Γ := Finset.univ.sup (normalizedCubicMinor D w δ a)
def IsAdmissibleBlock : Prop := if firstPairMaxRatio w a < 1 then normalizedFirstMinor D w a < firstPairMaxRatio w a * normalizedBracketSup D w a ∧ normalizedCubicMinor D w δ a 2 < firstPairMaxRatio w a * normalizedBracketSup D w a
  else firstPairMaxRatio w (swapPairs3 a) = 1 ∧ normalizedOcticDifference w a < 1 ∧ normalizedBracketPairMax D w a < normalizedBracketSup D w a ∧ normalizedCubicMinorSup D w δ a < normalizedBracketSup D w a
def octicPairingBoundTerm : Γ := normalizedBracketSup D w a ^ 4 * normalizedOcticDifference w a ^ 2 / (firstPairMaxRatio w a ^ 4 * max (normalizedOcticDifference w a) (w 4 * firstPairMaxRatio w a ^ 8))
def primaryBoundSquared : Γ := max (max ((normalizedBracketPairMax D w a * normalizedBracketSup D w a) ^ 2) (octicPairingBoundTerm D w a))
  (if normalizedOcticDifference w a < firstPairMaxRatio w a ^ 8 then w (weightedSymbol D δ a) ^ 2 else 0)
def chartBound5 : Γ := maxCoordValuation w a * if w (a 0) = maxCoordValuation w a then w (firstChartExpression D δ a)
  else if w (a 2) = maxCoordValuation w a then w (secondChartExpression D δ a) else w (secondChartExpression D δ ![a 0, a 2, a 1, a 3])
def chartBoundSup : Γ := Finset.univ.sup fun k => chartBound5 D w δ (kleinFourPermute k a)
def secondaryBound : Γ := if primaryBoundSquared D w δ a ≤ (w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2) ^ 2 then normalizedBracketPairMax D w a * normalizedBracketSup D w a
  else chartBoundSup D w δ a
def pairNormalizedMinorBound : Γ := normalizedBracketSup D w a / pairMaxRatio w a
def LocalConfiguration : Prop := normalizedOcticDifference w a < w 4 * pairMaxRatio w a ^ 8
def AdmissiblePairBounds (X : Γ) : Prop := ∃ s, IsAdmissibleBlock D w δ (homogeneous_vanish_of_generic s a) ∧ primaryBoundSquared D w δ (homogeneous_vanish_of_generic s a) = X ^ 2 ∧
  secondaryBound D w δ (homogeneous_vanish_of_generic s a) ≤ w 2 * X
def ValuationAdmissibility (X : Γ) : Prop := AdmissiblePairBounds D w δ a X ∧ (normalizedOcticDifference w a = pairMaxRatio w a ^ 8 ∨ w (weightedSymbol D δ a) = X)

variable (ζ : F)
def selectedColumn (q : Fin 3 × Bool) : Fin 4 → F := homogeneous_vanish_of_generic q.2 (reorderCoordinates ζ q.1 a)
def selectedPrimaryBoundSquared : Γ := if h : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) then primaryBoundSquared D w δ (selectedColumn a ζ h.choose)
  else if h : ∃ q, firstPairMaxRatio w (selectedColumn a ζ q) < 1 then
    max (normalizedFirstMinor D w (selectedColumn a ζ h.choose) * normalizedBracketSup D w a) (normalizedCubicMinor D w δ (selectedColumn a ζ h.choose) 2 ^ 2) ^ 2
  else max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 4
def selectedSecondaryBound : Γ := if h : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) then secondaryBound D w δ (selectedColumn a ζ h.choose)
  else if h : ∃ q, firstPairMaxRatio w (selectedColumn a ζ q) < 1 then chartBoundSup D w δ (selectedColumn a ζ h.choose) else chartBoundSup D w δ a
def IsSelectionBound (X : Γ) : Prop := (¬ ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q)) ∧ selectedPrimaryBoundSquared D w δ a ζ = X ^ 2 ∧ selectedSecondaryBound D w δ a ζ ≤ w 2 * X

def base_proof : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = derivativeBracket D a i j}
def comparisonList : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (derivativeBracket D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := kleinFourPermute k (reorderCoordinates ζ i a)
    [octicDifference b, weightedSymbol D δ b, firstChartExpression D δ b, secondChartExpression D δ b, secondChartExpression D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (scaledDeletedRowMinor D δ b)
def pairing_radical_bound : Set F := boundedLaurentProducts 200 (comparisonList D δ a ζ)

end ArithmeticCore.OcticBounds
