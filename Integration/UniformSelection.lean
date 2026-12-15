import P.M86123
import P.M09223
import RationalAbc.UniformTransfer.Assembly
import P.M04963
import P.M35315
import P.M74499
import P.M56765
import P.M06157
import Integration.Elimination
import P.M23522

/-!
# From height control and lifts to uniform prime selection

The inputs of this project 11 argument are the auxiliary estimate at the
chosen height (P.M67108, lines 54–61) and the family of lifts (P.M54950,
lines 17–19). The conclusion supplies the same bound for the minimum height
and the coefficient restriction across all admissible finite index sets.

The bound has two layers. First choose a scale t and use the lifts to realize
the prescribed finite set of sizes. This gives the selection rule for the
explicit growth function in P.M12451, line 6. Then P.M12451, lines 25–28,
combines that rule with the auxiliary estimate, passing through the finite
polynomial problems to obtain prime selection at the enlarged bound.
-/

namespace RationalAbcReading.Original

open w439130.w873140 renaming
  w779380 → AuxiliaryEstimate,
  w885786 → chosenHeight,
  w761092 → enlargeGrowth,
  w257939 → growthFunction,
  w269760 → assemble_uniform_bound,
  w763049 → apply_rule_with_height,
  w177196 → rule_of_scale_and_sizes,
  w724269 → choose_scale,
  w213048 → realize_sizes_of_lifts
open w439130.E.w969710 renaming w734085 → LiftFamily
open w439130.w564828 renaming w877623 → UniformBound
open w439130 renaming v285448 → PrimeSelectionBound
open w403962.w895625 renaming w244005 → local_polynomial_bound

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
  assemble_uniform_bound Elimination.extend_from_bounded_grid @estimate apply_rule_with_height
    local_polynomial_bound transfer_to_prime_selection
    (rule_of_scale_and_sizes choose_scale (realize_sizes_of_lifts @lifts))

end RationalAbcReading.Original
