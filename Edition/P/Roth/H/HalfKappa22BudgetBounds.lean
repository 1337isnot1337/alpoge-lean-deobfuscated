/- Reading edition
Proves an elementary inequality for natural numbers bounded by a parameter at least ten,
and applies it to verify the certificate weight budget for the halved kappa22 constant.
-/

module
public import P.Roth.W.WittRelationIdealDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem weight_le_half_pow_eight_and_double_le (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (hSumLe19 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have hFourLeSPowSix : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have hSqMulFourLeSPowEight : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ hFourLeSPowSix
      _ = S ^ 8 := by ring
  omega

theorem certificate_weight_budget : RelationWeightBoundInequalities := by
  intro N q d t u _ _
  simp only [halfRelationWeightBound, totalSize]
  refine weight_le_half_pow_eight_and_double_le _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ArithmeticCore.Roth2.Subspace2
