/- Reading edition
Proves Θ^K ≤ T^a from Θ^c ≤ T, bounds mixed T-power error expressions by T^(-1/2), and
bounds the ceiling of Θ⁴⁵⁰ and its square root by Θ⁴⁵¹ and Θ²²⁶.
-/

module

public import P.Zeta.S.SplitProfileApproximationData

@[expose] public section

namespace ZetaTheory.SieveParams.Sieve.CeilingPower

theorem pow_le_rpow_of_pow_le2 {Θ T a : ℝ} {c K : ℕ} (hΘ : 1 ≤ Θ) (hc : Θ ^ c ≤ T) (ha : 0 ≤ a)
    (hK : (K : ℝ) ≤ a * c) : Θ ^ K ≤ T ^ a := by
  have hThetaNonneg : 0 ≤ Θ := by linarith
  calc Θ ^ K = Θ ^ (K : ℝ) := (Real.rpow_natCast Θ K).symm
    _ ≤ Θ ^ ((c : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ (c : ℝ)) ^ a := Real.rpow_mul hThetaNonneg _ _
    _ = (Θ ^ c) ^ a := by rw [Real.rpow_natCast]
    _ ≤ T ^ a := Real.rpow_le_rpow (by positivity) hc ha

theorem le_neg_half_rpow_of_two_term_bound {Θ T x : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (hThetaPow228Le : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ))
    (hx : x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ))) :
    x ≤ T ^ (-(1 / 2 : ℝ)) := by
  have hTPos : 0 < T := by linarith
  have e1 : T ^ (-(13 / 20 : ℝ)) = T ^ (-(1 / 2 : ℝ)) * (T ^ (3 / 20 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]; norm_num
  have e2 : T ^ (-(9 / 10 : ℝ)) = T ^ (-(1 / 2 : ℝ)) * (T ^ (2 / 5 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]; norm_num
  have hB : Θ ^ 228 ≤ T ^ (2 / 5 : ℝ) :=
    hThetaPow228Le.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
  have hA : 0 < T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hTPos _
  have hP : 0 < Θ ^ 226 := by positivity
  have hP' : 0 < Θ ^ 227 := by positivity
  have h1 : Θ ^ 227 * (T ^ (3 / 20 : ℝ))⁻¹ ≤ 1 / 100 := by
    have hpos : 0 < T ^ (3 / 20 : ℝ) := Real.rpow_pos_of_pos hTPos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have e : Θ ^ 228 = Θ ^ 227 * Θ := pow_succ Θ 227
    nlinarith [mul_le_mul_of_nonneg_left hΘ hP'.le]
  have h2 : 3 * Θ ^ 226 * (T ^ (2 / 5 : ℝ))⁻¹ ≤ 1 / 100 := by
    have hpos : 0 < T ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hTPos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have e : Θ ^ 228 = Θ ^ 226 * (Θ * Θ) := by ring
    have hThetaSqLower : 10000 ≤ Θ * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hThetaSqLower hP.le]
  calc x ≤ _ := hx
    _ = T ^ (-(1 / 2 : ℝ)) * (Θ ^ 227 * (T ^ (3 / 20 : ℝ))⁻¹ + 3 * Θ ^ 226 * (T ^ (2 / 5 : ℝ))⁻¹) := by
        rw [e1, e2]; ring
    _ ≤ T ^ (-(1 / 2 : ℝ)) * 1 := by gcongr; linarith
    _ = _ := mul_one _

theorem ceil_pow_and_sqrt_ceil_pow_le {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 451 ∧ Real.sqrt ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 226 := by
  have h0 : 0 ≤ Θ ^ 450 := by positivity
  have h1 : (1 : ℝ) ≤ Θ ^ 450 := one_le_pow₀ (by linarith)
  have hc : ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 451 := by
    have := Nat.ceil_lt_add_one h0
    have e : Θ ^ 451 = Θ ^ 450 * Θ := pow_succ Θ 450
    nlinarith
  refine ⟨hc, ?_⟩
  have hThetaPowLeSq : Θ ^ 451 ≤ (Θ ^ 226) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  calc Real.sqrt ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Real.sqrt ((Θ ^ 226) ^ 2) := Real.sqrt_le_sqrt (hc.trans hThetaPowLeSq)
    _ = Θ ^ 226 := Real.sqrt_sq (by positivity)

end ZetaTheory.SieveParams.Sieve.CeilingPower
