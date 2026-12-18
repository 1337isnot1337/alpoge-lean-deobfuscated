import P.Roth.R.RecurrenceZeroBoundAssembly
import P.Roth.R.RecurrenceZeroIndexAssembly
import P.Roth.E.ExponentialPolynomialInterpolationBounds
import P.Roth.E.ExponentialPolynomialProgressionBounds
import P.Roth.S.ShiftOperatorRecurrenceSolutions
import P.Roth.E.ExponentialPolynomialInitialVanishing
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers
import P.Roth.I.IntegerRootCoefficientBound
import P.Roth.R.RecurrenceZeroFromRootFacts
import P.Roth.R.RecurrenceSequenceIterationFacts
import P.Roth.R.RecurrenceRootIntegralityBound
import P.Roth.S.SkolemPeriodAndBoundComputability
import P.Roth.R.RecurrenceBoundFromRootCriterion
import P.Roth.R.RecurrenceZeroBoundInduction
import SkolemZero.TrailingZeroShift
import SkolemZero.ComputePaddedRecurrenceTerms
import SkolemZero.DescribePeriodicZeros

/-!
# From arithmetic bounds to a computable description of the Skolem zeros

Two arithmetic inputs supply computable bounds on exponential sums and
generator discriminants. The periodicity proof uses them to show that
the zero predicate repeats strictly after the cutoff. Computability of
the cutoff and period is a separate calculation. Only then do we use
the sliding list evaluator to test the finite prefix and one period.

Source: project-03 P.M85133:55–60, `w333790`, the zero-description assembly. The arithmetic
premises remain hypotheses. This is not a reduction of the time needed
to compute the bounds, nor a new proof of their arithmetic estimates.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2

/-- The arithmetic estimates give periodicity of the zero predicate, not
periodicity of the values of the recurrence. The trailing-zero lemma
ensures the recurrence reduction applies without assuming full order. -/
private theorem periodicZerosFromArithmeticBounds
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    SkolemPeriodicBoundFromAux A C :=
  recurrence_bound_of_hypotheses
    exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
    rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts
    integer_root_abs_le_of_coeff_bound form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs
    zeros_periodic_of_exp_poly_repr_and_residue_collapse shiftAfterDroppingZeroLastCoefficient
    recurrence_zero_bound_by_induction A C

-- Project 03 · P.M85133 · lines 55–60 · w333790 · adapted
/-- The three teaching components assemble a finite description
under exactly the archived computable arithmetic hypotheses. -/
theorem describeSkolemZerosFromArithmeticBounds : SkolemZeroSetFromAux := by
  rintro ⟨inputA, inputAComputable, inputABound⟩ ⟨inputC, inputCComputable, inputCBound⟩
  let A : ℕ → ℕ → ℕ → ℕ := fun n e d => inputA (n, e, d)
  let C : ℕ → ℕ → ℕ := fun n d => inputC (n, d)
  have AComputable : Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) :=
    inputAComputable.of_eq fun _ => rfl
  have CComputable : Computable (fun q : ℕ × ℕ => C q.1 q.2) :=
    inputCComputable.of_eq fun _ => rfl
  -- Unlike the bounded search for a first zero, this needs only the
  -- cutoff for the periodicity, not the separate first-witness bound.
  obtain ⟨periodComputable, cutoffComputable, _⟩ :=
    computable_skolem_period_and_bounds A C AComputable CComputable
  have periodic := periodicZerosFromArithmeticBounds A C inputABound inputCBound
  exact computableZeroSetFromTailPeriodicity computePaddedRecurrenceTerms
    skolemResiduePeriod (zeroPeriodicityCutoff A C)
    periodComputable cutoffComputable periodic

end SkolemZeroTeaching
