/- Reading edition
Defines normalized weight ratios and their signed combination, together with the two
integer linear forms on the probability space built from three digit coordinates.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def clippedRamp (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def positivePartSlope (lam μ : ℝ) : ℝ := max μ 0 / lam

def signedRampDifference (t lam μ : ℝ) : ℝ := 2 * clippedRamp t μ - 1 - 2 * positivePartSlope lam μ

def packedDigitValue (H N' : ℕ) : SampleDomain → ℤ := fun o => lift2 (coord2 H 0) o + (H : ℤ) * lift2 (coord2 N' 1) o

def digitDifference (N' : ℕ) : SampleDomain → ℤ := fun o => lift2 (coord2 N' 2) o - lift2 (coord2 N' 1) o

def integerDigitPair (H N' : ℕ) : Fin 2 → SampleDomain → ℤ := ![packedDigitValue H N', digitDifference N']

end ZeroEstimates
