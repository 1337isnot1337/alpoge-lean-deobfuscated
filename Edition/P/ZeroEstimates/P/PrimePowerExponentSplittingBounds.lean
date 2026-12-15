/- Reading edition
Decomposes a prime-power exponent into three integer scales satisfying ordering relations,
power lower bounds against tolerance and growth parameters, and a combined logarithmic
upper bound.
-/

module
public import Mathlib

@[expose] public section

namespace ZeroEstimates

theorem exists_prime_power_exponent_split (c : ℕ) (q₀ : Nat.Primes) {n n₁ k : ℕ} {T τ Y β : ℝ} (hn : n ≤ n₁)
    (hT : (n : ℝ) + 2 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hβ : 1 ≤ β) (hInvBetaLe : β⁻¹ ≤ τ)
    (hY : 1 ≤ Y) (affine_height_le_projection_add_const : Y ^ n₁ * (β * T) ^ (10 * (c + 5) * (n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k)
    (affine_height_linear_forms_le_add_const : ((q₀ : ℕ) : ℝ) ^ (2 * k * (n₁ + 2)) ≤ Real.exp T) :
    ∃ b b₀ b₁ : ℕ, 1 ≤ b ∧ 2 * b * n ≤ b₁ ∧ b₁ + 2 * b * n + b ≤ b₀ ∧ 2 * b * n + n + 4 * b ≤ b₀ ∧
      2 * b * n + b₀ = k ∧ T ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b ∧ 8 * ((n : ℝ) + 1) / ((q₀ : ℕ) : ℝ) ^ b ≤ τ ∧
      32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ τ * ((q₀ : ℕ) : ℝ) ^ b₁ ∧ Y ^ n₁ * (β * T) ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b₁ ∧
      ((n : ℝ) + 2) * (2 * b * n + b + b₀ + b₁) * Real.log (q₀ : ℕ) ≤ T := by
  classical
  set q : ℝ := ((q₀ : ℕ) : ℝ) with hqDef2
  set B : ℝ := β * T with hSumEq17
  have hTwoLeQ : (2 : ℝ) ≤ q := by
    have h := q₀.2.two_le
    rw [hqDef2]
    exact_mod_cast h
  have hOneLtQ : (1 : ℝ) < q := by linarith
  have hQPos : (0 : ℝ) < q := by linarith
  have hNNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hTwoLeT : (2 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hBetaPos : (0 : ℝ) < β := by linarith
  have hTLeB : T ≤ B := le_mul_of_one_le_left hTPos.le hβ
  have hTwoLeB : (2 : ℝ) ≤ B := le_trans hTwoLeT hTLeB
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hqLeB : q ≤ B := le_trans hq₀ hTLeB
  have hOneLeTauBeta : 1 ≤ τ * β := by
    have h := mul_le_mul_of_nonneg_right hInvBetaLe hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at h
  have hOneLeYPow : (1 : ℝ) ≤ Y ^ n₁ := one_le_pow₀ hY
  obtain ⟨b, hb, hbMin⟩ : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b ∧ ∀ m < b, ¬ B ^ (c + 4) ≤ q ^ m := by
    have hex : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (B ^ (c + 4)) hOneLtQ
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h, pow_zero] at hb
      have h1 : (2 : ℝ) ^ (c + 4) ≤ B ^ (c + 4) := pow_le_pow_left₀ (by norm_num) hTwoLeB _
      have h2 : (1 : ℝ) < 2 ^ (c + 4) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    · exact h
  have hqPowLe : q ^ b ≤ B ^ (c + 5) := by
    have hlt : q ^ (b - 1) < B ^ (c + 4) := not_le.mp (hbMin (b - 1) (by omega))
    have hsplit : q ^ b = q ^ (b - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsplit, pow_succ]
    exact mul_le_mul hlt.le hqLeB hQPos.le (by positivity)
  obtain ⟨b₁', hbOneLower, hBOnePrimeMinimal⟩ : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b ∧
      ∀ m < b, ¬ Y ^ n₁ * B ^ (c + 6) ≤ q ^ m := by
    have hex : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (Y ^ n₁ * B ^ (c + 6)) hOneLtQ
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hX₁ : (1 : ℝ) ≤ Y ^ n₁ * B ^ (c + 6) := one_le_mul_of_one_le_of_one_le hOneLeYPow (one_le_pow₀ hB1)
  have hQPowBOnePrimeUpper : q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := by
    rcases Nat.eq_zero_or_pos b₁' with h | h
    · rw [h, pow_zero]
      nlinarith
    · have hlt : q ^ (b₁' - 1) < Y ^ n₁ * B ^ (c + 6) := not_le.mp (hBOnePrimeMinimal (b₁' - 1) (by omega))
      have hsplit : q ^ b₁' = q * q ^ (b₁' - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hlt.le hQPos.le
  set b₁ := max b₁' (2 * b * n) with hbOneDef
  have hQPowBOneUpper : q ^ b₁ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) := by
    have hOneLeBPow : (1 : ℝ) ≤ B ^ (2 * n * (c + 5)) := one_le_pow₀ hB1
    rcases le_total b₁' (2 * b * n) with h | h
    · rw [hbOneDef, max_eq_right h]
      have h1 : q ^ (2 * b * n) = (q ^ b) ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have h2 : (q ^ b) ^ (2 * n) ≤ (B ^ (c + 5)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hqPowLe _
      have h3 : (B ^ (c + 5)) ^ (2 * n) = B ^ (2 * n * (c + 5)) := by rw [← pow_mul]; ring_nf
      have h4 : (1 : ℝ) ≤ B * (Y ^ n₁ * B ^ (c + 6)) := one_le_mul_of_one_le_of_one_le hB1 hX₁
      rw [h1]
      calc (q ^ b) ^ (2 * n) ≤ B ^ (2 * n * (c + 5)) := h3 ▸ h2
        _ = 1 * B ^ (2 * n * (c + 5)) := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    · rw [hbOneDef, max_eq_left h]
      calc q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := hQPowBOnePrimeUpper
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) := mul_le_mul_of_nonneg_right hqLeB (by positivity)
        _ = B * (Y ^ n₁ * B ^ (c + 6)) * 1 := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_left hOneLeBPow (by positivity)
  have hkBound : 4 * b * n + b₁ + b ≤ k := by
    have hProductLeU : (c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5)) ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + b₁ + b) ≤ q ^ k := by
      calc q ^ (4 * b * n + b₁ + b) = (q ^ b) ^ (4 * n + 1) * q ^ b₁ := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * n + 1) * (B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hqPowLe _) hQPowBOneUpper (by positivity) (by positivity)
        _ = Y ^ n₁ * B ^ ((c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5))) := by
            rw [← pow_mul]; ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hProductLeU) (by positivity)
        _ ≤ q ^ k := affine_height_le_projection_add_const
    exact (pow_le_pow_iff_right₀ hOneLtQ).1 hle
  have hkCover : 4 * b * n + 4 * b + n ≤ k := by
    have hProductLeU : (c + 5) * (4 * (n + 1)) + n ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + 4 * b + n) ≤ q ^ k := by
      calc q ^ (4 * b * n + 4 * b + n) = (q ^ b) ^ (4 * (n + 1)) * q ^ n := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * (n + 1)) * B ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hqPowLe _) (pow_le_pow_left₀ hQPos.le hqLeB _)
              (by positivity) (by positivity)
        _ = B ^ ((c + 5) * (4 * (n + 1)) + n) := by rw [← pow_mul, ← pow_add]
        _ ≤ B ^ (10 * (c + 5) * (n + 1)) := pow_le_pow_right₀ hB1 hProductLeU
        _ = 1 * B ^ (10 * (c + 5) * (n + 1)) := by ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) := mul_le_mul_of_nonneg_right hOneLeYPow (by positivity)
        _ ≤ q ^ k := affine_height_le_projection_add_const
    exact (pow_le_pow_iff_right₀ hOneLtQ).1 hle
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, 2 * b * n + b₀ = k := ⟨k - 2 * b * n, by omega⟩
  have hEightLeTCube : (8 : ℝ) ≤ T ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwoLeT 3
    norm_num at h
    linarith
  have hTFifthLower : (32 : ℝ) ≤ T ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwoLeT 5
    norm_num at h
    linarith
  have hn1 : (n : ℝ) + 1 ≤ T := by linarith
  have hTFourthLower : 8 * ((n : ℝ) + 1) ≤ T ^ 4 := by
    have h : T ^ 4 = T ^ 3 * T := by ring
    rw [h]
    nlinarith
  have hTSixthLower : 32 * ((n : ℝ) + 1) ≤ T ^ 6 := by
    have h : T ^ 6 = T ^ 5 * T := by ring
    rw [h]
    nlinarith
  have hBetaLeFourth : β ≤ β ^ 4 := le_self_pow₀ hβ (by norm_num)
  have hBetaLeSixth : β ≤ β ^ 6 := le_self_pow₀ hβ (by norm_num)
  have hBetaTFourLe : β * T ^ 4 ≤ q ^ b := by
    calc β * T ^ 4 ≤ β ^ 4 * T ^ 4 := mul_le_mul_of_nonneg_right hBetaLeFourth (by positivity)
      _ = B ^ 4 := by rw [hSumEq17]; ring
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  have hQPowBOneLower : Y ^ n₁ * B ^ (c + 6) ≤ q ^ b₁ :=
    le_trans hbOneLower (pow_le_pow_right₀ hOneLtQ.le (le_max_left _ _))
  have h42 : 4 * b * n = 2 * (2 * b * n) := by ring
  refine ⟨b, b₀, b₁, hb1, le_max_right _ _, by omega, by omega, hb₀, ?_, ?_, ?_, ?_, ?_⟩
  · calc T ^ c ≤ B ^ c := pow_le_pow_left₀ hTPos.le hTLeB c
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  · rw [div_le_iff₀ (by positivity)]
    calc 8 * ((n : ℝ) + 1) ≤ T ^ 4 := hTFourthLower
      _ = 1 * T ^ 4 := by ring
      _ ≤ (τ * β) * T ^ 4 := mul_le_mul_of_nonneg_right hOneLeTauBeta (by positivity)
      _ = τ * (β * T ^ 4) := by ring
      _ ≤ τ * q ^ b := mul_le_mul_of_nonneg_left hBetaTFourLe hτ.le
  · have hBetaTSixLeQPow : Y ^ n₁ * (β * T ^ 6) ≤ q ^ b₁ := by
      calc Y ^ n₁ * (β * T ^ 6) ≤ Y ^ n₁ * (β ^ 6 * T ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeSixth (by positivity)) (by positivity)
        _ = Y ^ n₁ * B ^ 6 := by rw [hSumEq17]; ring
        _ ≤ Y ^ n₁ * B ^ (c + 6) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
        _ ≤ q ^ b₁ := hQPowBOneLower
    calc 32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ T ^ 6 * Y ^ n₁ := mul_le_mul_of_nonneg_right hTSixthLower (by positivity)
      _ = 1 * (T ^ 6 * Y ^ n₁) := by ring
      _ ≤ (τ * β) * (T ^ 6 * Y ^ n₁) := mul_le_mul_of_nonneg_right hOneLeTauBeta (by positivity)
      _ = τ * (Y ^ n₁ * (β * T ^ 6)) := by ring
      _ ≤ τ * q ^ b₁ := mul_le_mul_of_nonneg_left hBetaTSixLeQPow hτ.le
  · calc Y ^ n₁ * B ^ c ≤ Y ^ n₁ * B ^ (c + 6) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
      _ ≤ q ^ b₁ := hQPowBOneLower
  · have hN : (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ 2 * k * (n₁ + 2) := by
      have e : 2 * b * n + b + b₀ + b₁ ≤ 2 * k := by omega
      calc (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ (n + 2) * (2 * k) := Nat.mul_le_mul_left _ e
        _ ≤ (n₁ + 2) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * k * (n₁ + 2) := by ring
    have hSumLe : ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) := by
      exact_mod_cast hN
    have hLogBound : 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q ≤ T := by
      have h := Real.log_le_log (pow_pos hQPos _) affine_height_linear_forms_le_add_const
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h
      exact h
    calc ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) * Real.log q
        ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q :=
          mul_le_mul_of_nonneg_right hSumLe (Real.log_nonneg hOneLtQ.le)
      _ ≤ T := hLogBound

end ZeroEstimates
