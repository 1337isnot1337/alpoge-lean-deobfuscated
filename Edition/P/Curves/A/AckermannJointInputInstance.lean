/- Reading edition
Combines finite bad reduction, a monic genus-zero model and the height estimates to prove the discriminant version
of the Mordell bound with G(s) = ack 19 (s + 5). Comparison with Weil heights gives the moduli height bound.
-/

import P.Curves.B.BadLocusAndHeightConductorAssembly
import P.Curves.F.FamilyHeightAndFourPointAssembly
import P.Curves.D.DiscMordellBoundsAndNestedGrowth
import P.Curves.A.AckermannExplicitBoundBattery

namespace ArithmeticCore.SmoothCurveData

theorem importedDiscMordellWithAckermann : DiscMordell2 fun s => ack 19 (s + 5) :=
  disc_mordell_of_line_and_divisor (G' := fun s => ack 19 (s + 5)) importedFiniteBad pair_dictionary.genus_zero_monic_model (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((importedHeightAckermannBounds s).1 n le F E P u f α S deg a b c).trans
      (upper_bound2 S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((importedHeightAckermannBounds s).2 g pos).2 n le).1

theorem importedSharpMordellWithAckermann : ModuliHeightConductorBound fun s => ack 19 (s + 5) := weil_bound_of_disc_mordell importedWeilOfDiscs importedDiscMordellWithAckermann

end ArithmeticCore.SmoothCurveData
