/- Reading edition
Establishes bounded input lifts at level zero and derives the successor step through
explicit abc estimates, uniform coordinate approximation, and four-point hypotheses.
-/

module
public import P.PrimeCoordinates.A.AveragingAndProjectionDecrementPart2
public import P.PrimeCoordinates.T.TowerShiftBoundsAlongScalesPart2
import P.PrimeCoordinates.S.SymmetricSumProductIterationPart2
import P.PrimeCoordinates.F.FourPointLiftInductionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem explicit_abc_of_rat_approx {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasBoundedInputLifts d n C₀ j a c → ExplicitAbc d n C₀ j a' C' :=
  ImportedChain.eq_zero_of_zsmul_eq_zero hA h₀ hj a'
theorem aux_rat_approx_of_explicit_abc {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ExplicitAbc d n C₀ j a c → HasUniformCoordinateApproximation d n C₀ j a' C' :=
  ImportedChain.residue_zero_iff_exists_nsmul hA h₀ hj a'
theorem four_point_of_aux_and_rat_approx {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
      HasUniformCoordinateApproximation d n C₀ j a c → HasBoundedInputLifts d n C₀ j a c → FourPointHypotheses d n C₀ j a' C' :=
  ImportedChain.exists_transfer_parameters hA h₀ hj a'
theorem rat_approx_succ_of_four_point {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, FourPointHypotheses d n C₀ j a c → HasBoundedInputLifts d n C₀ (j + 1) a' C' :=
  ImportedChain.is_unit_of_componentwise_is_unit hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem rat_approx_zero (a : ℕ) : HasBoundedInputLifts d n C₀ 0 a 0 :=
  ImportedChain.hasBoundedInputLifts_zero hA a

end AuxiliaryTheory.PrimeCoordinates
