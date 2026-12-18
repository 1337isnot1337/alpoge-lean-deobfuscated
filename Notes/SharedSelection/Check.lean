import RationalAbc.Membership
import RationalAbc.Cutoff
import RationalAbc.LogGap
import RationalAbc.Certificates
import EffectiveRoth
import EffectiveSubspace
import Statements.AbcInequalityRationals
import Statements.EffectiveRoth
import Statements.EffectiveSubspace
import P.PrimeSelection.P.PrimeSelectionAndExplicitAbcBounds
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssembly
import P.Arithmetic.P.PrimeParameterLiftFamily
import Lean.Util.CollectAxioms

/-!
# One prime-selection bound for three teaching proofs

The three imports from the reading library supply a local estimate,
a construction of lifts and the argument combining them. The final steps below use
the teaching proofs and have the types published in the three statement files.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SharedSelection
open RationalAbcReading

-- Keep the four comparisons separate so a change in the growth bound
-- can be distinguished from a change in the terminal vanishing test.
set_option smartUnfolding false

theorem uniform_eq :
    @ArithmeticCore.AbcCriteria.UniformBound = @UniformFiniteBound := rfl

/-- The terminal test is exactly the vanishing condition in the library. -/
theorem prime_eq :
    @ArithmeticCore.PrimeSelectionVanishing = @PrimeSelection WeightedPoint.terminalVanishing := rfl

/-- The four inputs to the height bound occur in the same order. -/
theorem envelope_eq :
    ArithmeticCore.PrimeBounds.enlargeGrowth = heightEnvelope := rfl

theorem growth_eq :
    ArithmeticCore.PrimeBounds.explicitGrowth = explicitGrowth := rfl

/-- All three arguments need a prime avoiding the same terminal vanishing
condition, with the growth bound fixed before choosing the finite sets. -/
theorem select :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth) := by
  have supply := ArithmeticCore.PrimeBounds.uniform_prime_selection_bound
    @ArithmeticCore.PrimeBounds.local_estimate
    @ArithmeticCore.E.PrimeLifting.provide_lifts
  rw [uniform_eq, prime_eq, envelope_eq, growth_eq] at supply
  exact supply

/-- The certificate argument supplies the radical bound and its logarithmic companion. -/
theorem both_bounds : AbcInequalityRationals.Statement ∧ LogGap 12 78 := by
  have certificate := Certificates.certificate_from_balance Elimination.elimination
  -- Once c is large enough the certificate forces a lower bound on the radical.
  have above := logRadicalAbove_of_prime_selection WeightedPoint.terminalVanishing
    certificate Membership.radical_bound_from_certificate (heightEnvelope explicitGrowth) select
  -- A fixed cutoff gives abc. Allowing it to depend on c gives the gap estimate.
  exact ⟨abc_of_threshold_family _ above cutoff_bound,
    logGap_of_threshold_family _ above cutoff_bound⟩

theorem rational_abc : AbcInequalityRationals.Statement := both_bounds.1

/-- Roth specializes the same selector to three coordinates. -/
theorem effective_roth : EffectiveRoth.Statement :=
  EffectiveRothReading.effective_roth_of_uniform_selection select

/-- The number-field argument also uses the same selection bound.
Its assembly supplies elimination and the auxiliary polynomial internally. -/
theorem effective_subspace : EffectiveSubspace.Statement :=
  EffectiveSubspaceReading.effective_subspace_of_uniform_selection select

end SharedSelection

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SharedSelection.uniform_eq, ``SharedSelection.prime_eq,
      ``SharedSelection.envelope_eq, ``SharedSelection.growth_eq,
      ``SharedSelection.select, ``SharedSelection.both_bounds,
      ``SharedSelection.rational_abc, ``SharedSelection.effective_roth,
      ``SharedSelection.effective_subspace] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
