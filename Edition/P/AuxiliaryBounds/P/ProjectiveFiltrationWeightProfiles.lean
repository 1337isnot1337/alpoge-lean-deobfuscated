/- Reading edition
Constructs Frobenius projective filtrations from prime-field points and defines paired
weight profiles, an integrated difference of squares and complementary partial layers.
-/

module
public import P.AuxiliaryBounds.L.LayeredSumThresholdSplitting
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime]

def hEval6 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : FrobeniusProjectiveFiltration p M :=
  projectiveLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)

def positiveWeightExcess (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def scaledNormalizedWeight (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * limitDensity N fun v => d v m μ / μ.toNNReal

def upperProjectiveProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ZeroEstimates.cut2 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + positiveWeightExcess N (a - c) m μ) / 2

def lowerProjectiveProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ZeroEstimates.cut2 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - positiveWeightExcess N (a - c) m μ) / 2

def integratedSquareDifference (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in admissibleInterval p, ((scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2 - (positiveWeightExcess N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p

def complementaryLayerProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then indicatorWeight U else if i = m then (1 - ε) • indicatorWeight U else 0

def partialLayerProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then indicatorWeight U else if i = m then ε • indicatorWeight U else 0

variable {W : ResidueClosureModel p} {D : WeightedSupportData W}

def averagedProjectiveFiltration (S : Scheme2 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : SampleDomain → ZMod (p ^ n)) : FrobeniusProjectiveFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v

end ZeroEstimates.Cone
