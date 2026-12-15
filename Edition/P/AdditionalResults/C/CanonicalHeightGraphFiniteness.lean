/- Reading edition
Uses paired graph size bounds and a hypothesis on matrices annihilating fixed vectors to
derive the canonical height finiteness condition.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.L.LatticeTorsionCountsAndFiniteness
set_option autoImplicit false

theorem CanonicalHeights2.P.fin (hul : CanonicalHeights2.SubgroupClosurePeriodSubspace) : CanonicalHeights2.ThetaTorsionAndClosedSubgroupBounds := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, hcSpec⟩ := CanonicalHeights2.P.BasisChange3.both f.base.localShiftPoint.1 f.base.localShiftPoint.2 f.base.jet_block_map_eq_top f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K hKInput two => ?_, fun l hlInput => ?_⟩, ?_⟩
  · obtain ⟨U, N, hNSpec, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.hTheta30, f.ne, f.val⟩
    exact hcSpec K U N hNSpec hU (fun z a m => ⟨fun p => hKInput ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l hlInput.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right hlInput hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
