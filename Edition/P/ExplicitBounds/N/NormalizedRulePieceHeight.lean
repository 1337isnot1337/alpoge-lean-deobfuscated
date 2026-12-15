/- Reading edition
Shows that the integer logarithmic height at each admissible rule piece coordinate lies
between zero and one after division by the positive parameter J.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates

namespace ArithBounds.LatticeRealization

theorem rule_piece_normalized_height_bounds (T : ArithmeticCore.RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.WellFormed) (hIndexJ : 0 < J)
    (hV : ArithmeticCore.E.AdmissibleCoordinates T Q J q y e) (r : ArithmeticCore.Rule2 T.ι T.V) (hr : r ∈ T.rules)
    (f : ArithmeticCore.RulePiece T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J ≤ 1 := by
  have hLogValueNonneg : 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have hLocalBound := ((hV.sum_product_of_injective_placement r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg hLogValueNonneg hIndexJ.le, (div_le_one hIndexJ).2 ?_⟩
  nlinarith

end ArithBounds.LatticeRealization
