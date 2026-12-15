/- Reading edition
Combines finite bad loci, genus zero monic models and explicit iterated Ackermann
constants to prove effective conductor bounds for pairs, then moduli height conductor
bounds with constant depending on the field degree.
-/

import P.Curves.B.BadLocusAndHeightConductorAssembly
import P.Curves.F.FamilyHeightAndFourPointAssembly
import P.Curves.D.DiscMordellBoundsAndNestedGrowth

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

theorem effective_conductor_bound : DiscMordell2 (nestedBound2 24) :=
  disc_mordell_of_line_and_divisor importedFiniteBad pair_dictionary.genus_zero_monic_model (nested_bound_le_succ 23) (fun s => (importedMixedShimuraHeightsProof s).1)
    fun s g n pos le => (((importedMixedShimuraHeightsProof s).2 g pos).2 n le).1

theorem moduli_height_conductor_bound : ModuliHeightConductorBound (nestedBound2 24) := weil_bound_of_disc_mordell importedWeilOfDiscs effective_conductor_bound

end ArithmeticCore.SmoothCurveData
