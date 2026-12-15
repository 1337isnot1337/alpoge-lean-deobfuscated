/- Reading edition
Combines a number field degree bound and a height hypothesis to obtain a bounded integer
polynomial vanishing at the given complex number.
-/

import Mathlib
import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.PureShimura.B.BoundedAlgebraicIntegersSiegelLemma

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2

theorem complex_polynomial_bound_mono {R R' : ℕ} {x : ℂ} (h : flagWeightsSatisfy R x) (l : R ≤ R') : flagWeightsSatisfy R' x := by
  obtain ⟨P, p0, p1, p2, hPSpec⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), hPSpec⟩

theorem ack_one_le_ack_three (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem algebraic_bound_of_degree_and_height : algebraicBoundFromFieldAndHeight := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact complex_polynomial_bound_mono (PureShimura2.FurtherProperties.P.flagWeights_of_le (PureShimura2.FurtherProperties.P.indexWeight hH hz l) le_rfl) (ack_one_le_ack_three R)

end PureShimuraBounds2.Ackermann2
