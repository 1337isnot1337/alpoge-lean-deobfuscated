/- Reading edition
Defines a recursive threshold sequence, its decomposition, cumulative sums, midpoint
adjustments, and auxiliary profiles under explicit hypotheses on a decreasing sequence.
-/

module
public import Mathlib
public import P.ZeroEstimates.T.ThresholdIterationDefinitions

@[expose] public section

noncomputable section
namespace ZeroEstimates.ExceptionRate

open scoped BigOperators

variable (e al lamShift : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def exceptionRateNNReal : ℝ := 1 / 2 + e

def indicatorWeight : ℝ := 2 * al - 1 - 2 * lamShift

def thresholdCap : ℝ := min (1 / 2) (1 - al + lamShift)

def T : ℕ → ℝ
  | 0 => min (thresholdCap al lamShift) (ω 0 + 1 - exceptionRateNNReal e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - exceptionRateNNReal e)) (T i + ω i + ω (i + 1) - 2 * e))

def cappedThreshold (i : ℕ) : ℝ := if al - lamShift < T e al lamShift ω i then T e al lamShift ω i else min (T e al lamShift ω i) lamShift

def tau2 (i : ℕ) : ℝ := T e al lamShift ω i - cappedThreshold e al lamShift ω i

def q (i : ℕ) : ℝ := cappedThreshold e al lamShift ω i + ∑ l ∈ Finset.Ioo i n, (T e al lamShift ω l + cappedThreshold e al lamShift ω l)

def p (i : ℕ) : ℝ := q e al lamShift ω n i + tau2 e al lamShift ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al lamShift ω n i

def c' (i : ℕ) : ℝ := ω i + p e al lamShift ω n i

def mean2 (i : ℕ) : ℝ := (a' e al lamShift ω n (i + 1) + c' e al lamShift ω n i) / 2

def upperProfile2 : ℕ → ℝ
  | 0 => a' e al lamShift ω n 0
  | i + 1 => min (a' e al lamShift ω n (i + 1)) (mean2 e al lamShift ω n i)

def lowerProfile (i : ℕ) : ℝ := max (c' e al lamShift ω n i) (mean2 e al lamShift ω n i)

def scaledThreshold (i : ℕ) : ℝ := ThresholdIteration.upperThreshold2 (indicatorWeight al lamShift) e ω i

def sideLength3 (i : ℕ) : ℝ := ThresholdIteration.lowerThreshold2 e ω i

def upperExcess (i : ℕ) : ℝ := p e al lamShift ω n i + scaledThreshold e al lamShift ω i + cappedThreshold e al lamShift ω i

def lowerExcess (i : ℕ) : ℝ := q e al lamShift ω n i + sideLength3 e ω i - cappedThreshold e al lamShift ω i

def d (i : ℕ) : ℝ := upperExcess e al lamShift ω n i - lowerExcess e al lamShift ω n i

structure satisfiesStageHypotheses (i₀ : ℕ) : Prop where
  tPowInvPos : 0 < e
  power_bound : e ≤ 1 / 4
  hAlNonneg : 0 ≤ al
  al_le_one : al ≤ 1
  pos_twisted : 0 < lamShift
  nonneg5 : ∀ i, 0 ≤ ω i
  antitone3 : Antitone ω
  zero_of_ge : ∀ i, i₀ ≤ i → ω i = 0
  hOmegaStep : ∀ i, ω i ≤ ω (i + 1) + max (indicatorWeight al lamShift) 0
  hNBound5 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end ZeroEstimates.ExceptionRate
