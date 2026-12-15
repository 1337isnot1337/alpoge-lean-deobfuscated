/- Reading edition
Bounds the product of two profile code counts and an exponential counting factor by
exp(T⁴) under explicit parameter restrictions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations

@[expose] public section

noncomputable section
namespace ZetaTheory.RealizationSystem.ProfileCodeCounting

theorem card_le_pow_two_of_fixed_squares {T : ℝ} {c K n d N : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (hK : (K : ℝ) ≤ T) (hd : 9 * (d : ℝ) ≤ T)
    (hn : (n : ℝ) * (c * (c + 1) * Real.log T) ≤ T) (hN : (N : ℝ) ≤ T ^ c) :
    (((((N + 1) ^ K) ^ n) ^ d * (((N + 1) ^ K) ^ n) ^ d * (⌊Real.exp T⌋₊ + 1) : ℕ) : ℝ) ≤ Real.exp (T ^ 4) := by
  have hTPos : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set L := Real.log T
  have hOneLeTPow : (1 : ℝ) ≤ T ^ c := one_le_pow₀ (by linarith)
  have hx : (N : ℝ) + 1 ≤ Real.exp ((c + 1) * L) := by
    have h1 : (T : ℝ) ^ (c + 1) = Real.exp ((c + 1) * L) := by
      rw [← Real.exp_log (pow_pos hTPos (c + 1)), Real.log_pow]
      push_cast
      rfl
    rw [← h1, pow_succ]
    nlinarith
  set m := K * n * d
  have hIteratedPowLeExp : ((((N : ℝ) + 1) ^ K) ^ n) ^ d ≤ Real.exp (m * ((c + 1) * L)) := by
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hx _
  have hFloorExpAddOneLe : ((⌊Real.exp T⌋₊ : ℕ) : ℝ) + 1 ≤ Real.exp (T + 1) := by
    have hf : ((⌊Real.exp T⌋₊ : ℕ) : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos T).le
    have he1 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hTPos.le
    have hTwoLeExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hnc : (n : ℝ) * ((c + 1) * L) ≤ T := by
    have h0 : 0 ≤ (n : ℝ) * ((c + 1) * L) := by positivity
    have h2 : (n : ℝ) * (c * (c + 1) * L) = c * ((n : ℝ) * ((c + 1) * L)) := by ring
    nlinarith
  have hm : (m : ℝ) * ((c + 1) * L) ≤ T * (T / 9) * T := by
    have h3 : (m : ℝ) * ((c + 1) * L) = (K : ℝ) * d * ((n : ℝ) * ((c + 1) * L)) := by
      simp only [m]
      push_cast
      ring
    rw [h3]
    have hd' : (d : ℝ) ≤ T / 9 := by linarith
    have hKdLeTProduct : (K : ℝ) * d ≤ T * (T / 9) := mul_le_mul hK hd' (by positivity) hTPos.le
    exact mul_le_mul hKdLeTProduct hnc (by positivity) (by positivity)
  have hExponentSumLeTFourth : 2 * ((m : ℝ) * ((c + 1) * L)) + (T + 1) ≤ T ^ 4 := by
    have h2 : 100 * T ≤ T ^ 2 := by nlinarith
    have h3 : 100 * T ^ 2 ≤ T ^ 3 := by nlinarith
    have h4 : 100 * T ^ 3 ≤ T ^ 4 := by nlinarith
    have h5 : T * (T / 9) * T = T ^ 3 / 9 := by ring
    linarith
  push_cast
  calc ((((N : ℝ) + 1) ^ K) ^ n) ^ d * ((((N : ℝ) + 1) ^ K) ^ n) ^ d * (((⌊Real.exp T⌋₊ : ℕ) : ℝ) + 1)
      ≤ Real.exp (m * ((c + 1) * L)) * Real.exp (m * ((c + 1) * L)) * Real.exp (T + 1) := by
        gcongr
    _ = Real.exp (2 * ((m : ℝ) * ((c + 1) * L)) + (T + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (T ^ 4) := Real.exp_le_exp.mpr hExponentSumLeTFourth

end ZetaTheory.RealizationSystem.ProfileCodeCounting
