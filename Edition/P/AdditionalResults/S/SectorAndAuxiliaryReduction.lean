/- Reading edition
Establishes the sector and auxiliary inputs by applying the point separation reduction
with the supplied nonvanishing and compatibility conditions.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.B.BiquadraticFormsAndTorsionReduction
set_option autoImplicit false

theorem CanonicalHeights2.P.nat_degree_pos_and_separable_C_mul : CanonicalHeights2.TorsionReductionRigidity := fun _ _ _ _ _ L _ _ _ _ c hC g hG hn cg =>
  CanonicalHeights2.P.QuadraticPairing.sub_proportional_zero_of_torsion_congruent hC (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 hG hn cg
