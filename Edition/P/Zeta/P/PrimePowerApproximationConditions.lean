/- Reading edition
Defines an energy difference, modular shift, scale bounds, approximation tolerances, and
conditions controlling norms, Gram pairings, path approximations, and shifted
correlations.
-/

module

public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.A.ActionCloseness
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

def energyDistanceSq2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  crossEnergy n a a + crossEnergy n b b - 2 * crossEnergy n a b

def addLiftedResidue (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def isAdmissible2 (sc : InfiniteDepthScaling) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def lowDigitSum (sc : InfiniteDepthScaling) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def thirdOrderTolerance (sc : InfiniteDepthScaling) : ℝ := lowDigitSum sc 3

structure CellApproximationBounds {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : CellStableFamily w sc q a) : Prop where
  norm_sq_eq_weighted_step_sum : ∀ X : SampleDomain → ZMod q, Uniform2 X → |norm2 (ζ.Y X) ^ 2 - crossEnergy sc.n a a| ≤ 1 / sc.T
  hGramClose : ∀ X : SampleDomain → ZMod q, Uniform2 X →
    |pairing2 (ζ.Y X) (partitionValue w.A.toEquivariantModel X) - totalWeight5 sc.n a| ≤ 1 / sc.T
  approx : ∀ X : SampleDomain → ZMod q, Uniform2 X → w.PathApproximation (ζ.Y X) sc.G sc.G (1 / sc.T)

def decayHypothesis (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.VanishingWeights sc Q a,
    ∀ (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q'), Uniform2 (fun o => (B o, X o)) →
      pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤ (sc.T ^ 3)⁻¹

end ZetaTheory.PrimePowerApproximation
