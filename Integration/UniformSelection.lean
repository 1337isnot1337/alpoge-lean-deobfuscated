import Integration.GeometricLengths
import P.M35315

/-!
# From height control and lifts to uniform prime selection

The inputs of this project 11 argument are the auxiliary estimate at the
chosen height (P.M67108, lines 54–61) and the family of lifts (P.M54950,
lines 17–19). The conclusion supplies the same bound for the minimum height
and the coefficient restriction across all admissible finite index sets.

The bound has two layers. First choose a scale t and use the lifts to realize
the prescribed finite set of sizes. This gives the selection rule for the
explicit growth function in P.M12451, line 6. For P.M12451, lines 25–28,
read this rule and the auxiliary estimate in one length model. The
standalone proofs of rescaling, the finite polynomial reduction and
transfer then give prime selection at the enlarged bound.
-/

namespace RationalAbcReading.Original

open w439130.w873140 renaming
  w779380 → AuxiliaryEstimate,
  w885786 → chosenHeight,
  w761092 → enlargeGrowth,
  w257939 → growthFunction,
  w177196 → rule_of_scale_and_sizes,
  w213048 → realize_sizes_of_lifts
open w439130.E.w969710 renaming w734085 → LiftFamily
open w439130.w564828 renaming w877623 → UniformBound
open w439130 renaming v285448 → PrimeSelectionBound

-- Project 11 · P.M74499 · lines 10–67
theorem choose_scale : w439130.w873140.w675897 := intermediateScaleBound

-- Project 11 · P.M00169 · lines 23–61
-- Apply the square envelope to any uniform preliminary estimate.
-- The archived proposition is P.M09223, line 43.
set_option smartUnfolding false in
theorem transfer_to_prime_selection : w439130.w564828.w192611 :=
  UniformTransfer.uniform_transfer UniformTransfer.pointwise_transfer_holds

-- Project 11 · P.M95433 · lines 14–19
-- The original section variables are explicit here, in their original order.
theorem uniform_selection_of_inputs
    (estimate : AuxiliaryEstimate chosenHeight) (lifts : LiftFamily) :
    UniformBound PrimeSelectionBound (enlargeGrowth growthFunction) :=
  uniform_selection_of_geometric_estimates (geometric_length_estimate_of @estimate)
    (geometric_rule_estimate (rule_of_scale_and_sizes choose_scale (realize_sizes_of_lifts @lifts)))

end RationalAbcReading.Original
