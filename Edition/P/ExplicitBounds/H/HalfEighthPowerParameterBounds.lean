/- Reading edition
Bounds a combination of recursive parameters by half an eighth power and shows that twice
the resulting integer bound does not exceed κ22.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
theorem parameter_sum_le_half_eighth_power (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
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

theorem recursive_parameter_half_kappa22_bounds : CertificateWeightBudget := by
  intro N q d t u _ _
  simp only [halfKappa22, importedKappa22]
  refine parameter_sum_le_half_eighth_power _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ArithBounds.SubspaceTheorem2
