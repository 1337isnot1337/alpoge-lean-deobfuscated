/- Reading edition
Defines a clamped predecessor sequence, two averaged half-step thresholds reduced by an
error, their mean as one iteration step, and the N-fold iterate started at zero.
-/

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration

def shiftedProfile2 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def upperThreshold2 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((shiftedProfile2 γ om i + om i) / 2 - e) 0

def lowerThreshold2 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def doubleLowerThreshold (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (upperThreshold2 γ e om i + lowerThreshold2 e om i) / 2

def iterate_bound_of_nonneg_gain (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (doubleLowerThreshold γ e)^[N] 0

end ZeroEstimates.ThresholdIteration
