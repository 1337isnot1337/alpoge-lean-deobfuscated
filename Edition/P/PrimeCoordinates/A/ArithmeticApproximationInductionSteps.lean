/- Reading edition
Under DegreeEstimates and 10 ≤ C₀, start with bounded lifts at level zero. For j
< n, pass from bounded lifts to prime shifts, uniform coordinates and
HasLevelCoordinateLift, then recover bounded lifts at j + 1.
-/

module

public import P.PrimeCoordinates.E.EnergyDecrementAcrossPrimes
public import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.S.SumProductIterationAndLabelSymmetry
import P.PrimeCoordinates.C.CoordinateApproximationInductionStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem prime_shift_approx_of_bounded_input_lifts {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasBoundedInputLifts d n C₀ j a c → HasRationalPrimeShiftApproximation d n C₀ j a' C' :=
  ImportedChain.obtain_prime_shift_approx hA h₀ hj a'
theorem uniform_coord_approx_of_prime_shift_approx {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasRationalPrimeShiftApproximation d n C₀ j a c → HasUniformCoordinateApproximation d n C₀ j a' C' :=
  ImportedChain.obtain_uniform_coord_approx hA h₀ hj a'
theorem four_point_of_coord_approx_and_lifts {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasUniformCoordinateApproximation d n C₀ j a c → HasBoundedInputLifts d n C₀ j a c →
        HasLevelCoordinateLift d n C₀ j a' C' :=
  ImportedChain.obtain_four_point_bound hA h₀ hj a'
theorem bounded_input_lifts_succ_of_four_point {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasLevelCoordinateLift d n C₀ j a c → HasBoundedInputLifts d n C₀ (j + 1) a' C' :=
  ImportedChain.obtain_bounded_input_lifts_succ hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem bounded_input_lifts_zero (a : ℕ) : HasBoundedInputLifts d n C₀ 0 a 0 :=
  ImportedChain.hasBoundedInputLifts_zero hA a

end AuxiliaryTheory.PrimeCoordinates
