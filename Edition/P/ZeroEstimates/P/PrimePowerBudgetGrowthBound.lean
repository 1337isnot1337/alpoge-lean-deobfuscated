/- Reading edition
Shows that the assumed lower bound on M covers the explicit product required for prime
power allocation when R ≤ n + 1 and the exponents are sufficiently separated.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScalingConsequences

theorem prime_power_budget_product_le_capacity {T β Y supportedSet q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (hOneLeC14 : 1 ≤ supportedSet) (hExpNonneg3 : supportedSet ≤ T) (hOneLeQ4 : 1 ≤ q) (hq : q ≤ T) (hOneLeD13 : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← hBDef] at hM
  have hTLeB : T ≤ B := by rw [hBDef]; nlinarith
  have hBetaLeB : β ≤ B := by rw [hBDef]; nlinarith
  have hHundredLeB : 100 ≤ B := le_trans hT hTLeB
  have hB1 : 1 ≤ B := by linarith
  have hParamLeB : supportedSet ≤ B := hExpNonneg3.trans hTLeB
  have hQLeB : q ≤ B := hq.trans hTLeB
  have hDLeB : d ≤ B := hd.trans hTLeB
  have hRLeNSucc : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have hEightMulRSuccLeBSq : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have hOneLeYPow : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hProductBound : T * ((T ^ 20) ^ c₁ * (supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have hProductPowBound : (T * ((T ^ 20) ^ c₁ * (supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) hProductBound _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have hBetaMulTPowLeBPow : β * T ^ 20 ≤ B ^ 20 := by
    rw [hBDef, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have hYPowProductAddOneBound : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have hSumLeBNinth : supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : supportedSet ^ 4 * (supportedSet ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have hExponentBound : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end ZeroEstimates.Field.Quantitative2.ScalingConsequences
