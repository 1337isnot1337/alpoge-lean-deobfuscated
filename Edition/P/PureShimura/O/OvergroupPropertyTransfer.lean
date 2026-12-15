/- Reading edition
Shows that a bounded-ring property holding for a subgroup passes to any intermediate
subgroup between it and the congruence group, provided the smaller subgroup is admissible.
-/

import P.PureShimura.E.EtaleChartUpwardAndMainAssemblies
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.E.EtaleDescentThroughInvariants
set_option autoImplicit false
namespace PureShimura2.Lattice3.SpanProof
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius

theorem property_transfers_to_overgroup : EtaleChartUpwardClosed := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.logT A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.A_top_le_B b, fun c hc s hs => subring_awayMap_etale_finite_descends _ (fun f h => m.mem_integral_iff.2 ((m.mem_integral_iff.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.mem_integral_iff.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.diagonal_equalizer_stable V (b u) k, ?_⟩) fun y k => (m.mem_integral_iff.1 k).1 g u,
      (m.mem_integral_iff.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (rho_rho_inv g y).symm]
  exact l'.diagonal_equalizer_stable V (inv_mem (b u)) k

end PureShimura2.Lattice3.SpanProof
