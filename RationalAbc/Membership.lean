import RationalAbc.Membership.CoordinateSubstitution
import RationalAbc.Membership.SubstitutionWeights
import RationalAbc.Membership.FactorMembership
import RationalAbc.Membership.WeightTransfer
import RationalAbc.Membership.FirstStage
import RationalAbc.Membership.SecondStage
import RationalAbc.WeightedPoint

/-!
# The two membership stages for rational abc

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M51623.

In stage one, substitute the coordinates of each factor in turn.
Each nonzero Taylor term is a bounded-weight multiple of an element
of the relation space or of the required power of the factor.
This puts the embedded certificate space in stage one.

In stage two, decompose the fixed power of Y(X + Y) twice using the
homogeneous certificate. Each identity supplies one of the two active
factor tests. The selected prime forces the lift of this polynomial to
vanish, contradicting the nonzero value computed in WeightedPoint.
-/

open RationalAbcReading.WeightedPoint

namespace RationalAbcReading.Membership

-- Project 11 · P.M51623 · line 29 · adapted
-- Separate the three applications in the assembly to show their inputs.
theorem factors : FactorMembership :=
  factor_membership coordinate_substitution substitution_weights

theorem first_stage : FirstStageMembership :=
  first_stage_membership weight_transfer factors

theorem second_stage : SecondStageMembership :=
  second_stage_membership weight_transfer first_stage

-- Project 11 · P.M51623 · lines 28–29 · adapted
-- The arithmetic implication now follows from the proved membership statement.
theorem radical_bound_from_certificate :
    LogBoundFromCertificate Certificates.homogeneousCertificate (PrimeSelection terminalVanishing) :=
  radical_bound second_stage

end RationalAbcReading.Membership
