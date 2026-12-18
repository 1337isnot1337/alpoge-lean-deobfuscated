/- Reading edition
From growth relations among moduli q, q′ and N1, deduces ordering, domination of
3^m(m+1)q′T^10 by q, logarithmic size bounds by T^(1/1000), one at most log q, and log q
powers bounded by T.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

noncomputable section

namespace ZetaTheory.Full2.ConeApproximationAssembly.ModuliSizeBounds

open ZeroEstimates

theorem moduli_size_consequences {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {c : ℕ} (hc : 2000 ≤ c) {Θ : ℝ} (hΘ : 1 ≤ Θ)
    {r m : ℕ} (hmLeR : m ≤ r) {q q' N₁ : ℕ} [NeZero q] [NeZero q'] [NeZero N₁]
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') (hq : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (hLogQLe : Real.log q ^ c ≤ sc.T) :
    (q' : ℝ) ≤ q ∧ 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q ∧
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      1 ≤ Real.log q ∧ ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ sc.T := by
  have hTenPowLeT : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  generalize sc.T = T at hTenPowLeT hq hLogQLe ⊢
  have hTenLeT : (10 : ℝ) ≤ T :=
    ((pow_one (10 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hTenPowLeT
  have h2 : (2 : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by
    have hTwoPowLeT : (2 : ℝ) ^ 2000 ≤ T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 2000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 2000 ≤ 5000))).trans hTenPowLeT
    calc (2 : ℝ) = ((2 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hTwoPowLeT (by positivity)
      _ = T ^ (1 / 2000 : ℝ) := by norm_num
  clear hTenPowLeT
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hTenLeT
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeQPrime : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hN1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hOneLeThreePow : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT
  have hfac : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeThreePow hr1) hOneLeTPowTen
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * T ^ 10) := mul_le_mul_of_nonneg_left hfac (by linarith)
      _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
      _ ≤ q := hq
  have hTPowTenLeQ : T ^ 10 ≤ (q : ℝ) := by
    calc T ^ 10 = 1 * T ^ 10 := (one_mul _).symm
      _ ≤ (q' * 3 ^ r * ((r : ℝ) + 1)) * T ^ 10 :=
          mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeQPrime hOneLeThreePow) hr1)
            (by linarith)
      _ ≤ q := hq
  have hTLeQ : T ≤ (q : ℝ) := (le_self_pow₀ hOneLeT (by norm_num)).trans hTPowTenLeQ
  have hOneLeLogQ : 1 ≤ Real.log q := by
    have he : Real.exp 1 ≤ (q : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) he
  have hLogQPowLeT : ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ T := fun c' hc' =>
    (pow_le_pow_right₀ hOneLeLogQ hc').trans hLogQLe
  have hc0 : c ≠ 0 := by omega
  have hlq : Real.log q ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log q ≤ T ^ ((c : ℝ)⁻¹) := by
      calc Real.log q = (Real.log q ^ c) ^ ((c : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ T ^ ((c : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (by linarith) _) hLogQLe (by positivity)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT ?_)
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2000)
    exact_mod_cast hc
  have hsplit : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hTPos]
    norm_num
  have hLogQPrimeLeLogQ : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) hQPrimeLeQ
  have hsum : Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) := by
    rw [hsplit]
    nlinarith
  have hNOneLeQPrime : (N₁ : ℝ) ≤ q' := by
    have hOneLeThetaRpow : (1 : ℝ) ≤ Θ ^ ((c : ℝ) * Θ) :=
      Real.one_le_rpow hΘ (mul_nonneg (Nat.cast_nonneg c) (by linarith))
    calc (N₁ : ℝ) = N₁ * 1 := (mul_one _).symm
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hOneLeThetaRpow (by linarith)
      _ ≤ q' := hq'
  have hLogQPrimeNonneg : 0 ≤ Real.log q' := Real.log_nonneg hOneLeQPrime
  have hLogNOneLeLogQ : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (hNOneLeQPrime.trans hQPrimeLeQ)
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hmLeR
  have hm : (m : ℝ) + 1 ≤ r + 1 := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hmLeR
    linarith
  refine ⟨hQPrimeLeQ, ?_, hsum, by linarith, hOneLeLogQ, hLogQPowLeT⟩
  calc 3 ^ m * ((m : ℝ) + 1) * q' * T ^ 10 = (3 ^ m * ((m : ℝ) + 1)) * (q' * T ^ 10) := by ring
    _ ≤ (3 ^ r * ((r : ℝ) + 1)) * (q' * T ^ 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 hm (by positivity) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
    _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
    _ ≤ q := hq

end ZetaTheory.Full2.ConeApproximationAssembly.ModuliSizeBounds

end
