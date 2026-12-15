/- Reading edition
Normalizes a nonzero polynomial to monic form and bounds the height of any extension field
root by twice the coefficient height bound times n + 1, plus one.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial StatementData

theorem root_height_le_of_coeff_bound : RootHeightBound3 := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have hQRoot : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have hbNonneg : 0 ≤ b := (ht_nonneg _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := ht_mul_le _ _
      _ ≤ b + b := by rw [ht_inv]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : coefficientHeightSum Q ≤ (n + 1) * (2 * b) := by
    calc coefficientHeightSum Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have hLogTwoLe : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ coefficientHeightSum Q + Real.log 2 := height_root_le_poly_height_add_log_two hmonic hQRoot
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end ArithmeticResults.HomogeneousMap
