/- Reading edition
Converts explicit exponential tower estimates into Ackermann bounds for reciprocals of
positive constants arising in two equivariant estimates.
-/

import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.H.HolomorphicGridVanishingEstimates

set_option autoImplicit false
namespace PureShimuraBounds2.WeightedTensor.EquivariantExponentBounds
theorem tower_bound_le_growth2 (k R : ℕ) : GrowthBounds.E k R ≤ PureShimuraBounds2.A k R := by
  have t : ∀ x j, GrowthBounds.slotDegree j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [GrowthBounds.tower_succ2, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [GrowthBounds.E_succ, PureShimuraBounds2.Setup6.A_succ_eq]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (GrowthBounds.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ GrowthBounds.E k R) : (Lower x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (tower_bound_le_growth2 k R)))
theorem exists_lower_bound_of_four_places (o : Siegel2.placesFour) (g : ℕ) (h : 0 < c) : ExponentVector ((Condition g).conj2 (Lower c)) 4 Lower (rowSchedule fun _ : True => o g c h) :=
  .ofA (j := 2) (o g c h) fun R b s => (Siegel2.explicit_reduced_metric_bounds g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem exists_lower_bound_of_weighted_norm (o : Siegel2.WeightedSlTwoNormEstimate) (g : ℕ) (h : 0 < c) : ExponentVector ((Condition (g + g)).conj2 (Lower c)) 3 Lower (rowSchedule fun _ : True => o (Siegel2.SymplecticIndex g) c h) :=
  .ofA (j := 1) (o _ c h) fun R b s => (Siegel2.explicit_inverse_weighted_estimate (Siegel2.SymplecticIndex g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end PureShimuraBounds2.WeightedTensor.EquivariantExponentBounds
