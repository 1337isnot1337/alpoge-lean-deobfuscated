/- Reading edition
Combines growth, scale, projection and threshold hypotheses to bound a product of
logarithmic and squared terms by N times the main parameter β.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ParameterAssembly2

theorem succ_mul_linear_le_of_large_bound {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem log_square_terms_le_mul {T β N R G' upperThreshold baseSubmodule B₁ B₂ supportedSet : ℝ} {c c₁ exponent18 k : ℕ}
    (hT : 2 ≤ T) (hExpNonneg3 : 1 ≤ supportedSet) (hGPowLe : supportedSet ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (hRPowLe : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (hOneLeG8 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (hExpLe21 : exponent18 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (exponent18 + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (hBOneNonneg : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (hB2Nonneg : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (hOneLeRs : 1 ≤ upperThreshold) (hRs : upperThreshold ≤ (N * R * T ^ 20) ^ exponent18 + (T ^ k) ^ (c₁ + 110)) (hTermNonneg26 : 0 ≤ baseSubmodule)
    (hBs : baseSubmodule ≤ N * G' + (N * R * T ^ 20) ^ exponent18 + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ exponent18 + 2 * B₁ + B₂ +
        100 * supportedSet * upperThreshold * Real.log (100 * upperThreshold / ((T ^ k) ^ 20)⁻¹) +
        100 * supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log (100 * supportedSet * (22 * upperThreshold + 56) *
          (2 * baseSubmodule + 2 * B₁ + 100 * supportedSet * upperThreshold * Real.log (100 * upperThreshold / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have hOneLeT : (1:ℝ) ≤ T := by linarith
  have hTNonneg : (0:ℝ) ≤ T := by linarith
  have hOneLeBeta : (1:ℝ) ≤ β := le_trans (one_le_pow₀ hOneLeT) hβ
  have hBetaNonneg : (0:ℝ) ≤ β := by linarith
  have hRNonneg : (0:ℝ) ≤ R := by linarith
  have hNNonneg : (0:ℝ) ≤ N := by linarith
  have hDNonneg : (0:ℝ) ≤ supportedSet := by linarith
  have hUpperThresholdNonneg : (0:ℝ) ≤ upperThreshold := by linarith
  have hGPrimeNonneg : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, hMZeroDef⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have hKAddTwo : k + 2 ≤ M0 := by rw [hMZeroDef]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have hOneLeTPowMZero : 1 ≤ T ^ M0 := one_le_pow₀ hOneLeT
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le hOneLeTPowMZero hR
  have hg0 : 0 ≤ g := by linarith
  have hTPowLeG : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ hOneLeT hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have hRLeG : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left hRNonneg hOneLeTPowMZero
  have hTLeG3 : T ≤ g := by simpa using hTPowLeG 1 (by omega)
  have hHundredLeG2 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := hTPowLeG 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have hOneLeGPow : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ hOneLeT
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have hNLeG : N ≤ g := hN'.trans (hTPowLeG _ (by omega))
  have hTPowTwentyLeG : T ^ 20 ≤ g := hTPowLeG 20 (by omega)
  have hOneLeBetaMulGPrime : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeG8
  have hLogBetaGPrimeNonneg : 0 ≤ Real.log (β * G') := Real.log_nonneg hOneLeBetaMulGPrime
  have hLogBetaGPrimeLeG : Real.log (β * G') ≤ g := hG'.trans hTPowTwentyLeG
  have hNRTPowLeGCube : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ exponent18 ≤ g ^ (21 * exponent18 + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ exponent18 ≤ g ^ (4 * exponent18) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 exponent18
    have h3 : g ^ (4 * exponent18 + 1) = g ^ (4 * exponent18) * g := pow_succ _ _
    have h4 := hgp (4 * exponent18 + 1) (21 * exponent18 + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * exponent18))
    linarith
  have hWeightedBLeGCube : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have hNTPowLeShiftedPowSq : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ hOneLeT (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) hNTPowLeShiftedPowSq _
        _ = (T ^ M0) ^ 2 := by rw [hMZeroDef]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (hTPowLeG M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * exponent18 + 131) := hWeightedBLeGCube.trans (hgp _ _ (by omega))
  have hNRTPowOffsetBound : (N * R * T ^ 20) ^ exponent18 ≤ g ^ (3 * exponent18) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hNRTPowLeGCube exponent18
  have hUpperThresholdLeGPow : upperThreshold ≤ g ^ (3 * exponent18 + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ hOneLeT (by rw [hMZeroDef]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (hTPowLeG M0 le_rfl) 3
    have h3 := hgp (3 * exponent18) (3 * exponent18 + 3) (by omega)
    have h4 := hgp 3 (3 * exponent18 + 3) (by omega)
    have h5 : g ^ (3 * exponent18 + 4) = g ^ (3 * exponent18 + 3) * g := pow_succ _ _
    have hGPowMulTwoLeMulG := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * exponent18 + 3))
    linarith
  have hTPowLe7 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (hTPowLeG k (by omega)) 20
  have hOneLeTPowKPowTwenty : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ hOneLeT)
  have hWLeG : supportedSet ≤ g := (le_self_pow₀ hExpNonneg3 (by norm_num : (10:ℕ) ≠ 0)).trans (hGPowLe.trans hTLeG3)
  set logArgument := 100 * upperThreshold * (T ^ k) ^ 20 with hX1
  have hOneLeX3 : 1 ≤ logArgument := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) hOneLeTPowKPowTwenty
  have hLogArgumentLeGPow : Real.log logArgument ≤ g ^ (3 * exponent18 + 25) := by
    calc Real.log logArgument ≤ logArgument := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * exponent18 + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * exponent18 + 25) := by ring
  have hLogArgumentNonneg : 0 ≤ Real.log logArgument := Real.log_nonneg hOneLeX3
  have hScaledLogNonneg : 0 ≤ 100 * supportedSet * upperThreshold * Real.log logArgument := by positivity
  have hC : 100 * supportedSet * upperThreshold * Real.log logArgument ≤ g ^ (6 * exponent18 + 31) := by
    calc 100 * supportedSet * upperThreshold * Real.log logArgument ≤ g * g * g ^ (3 * exponent18 + 4) * g ^ (3 * exponent18 + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * exponent18 + 31) := by ring
  have hC' : 100 * supportedSet * upperThreshold * Real.log logArgument ≤ g ^ (21 * exponent18 + 131) := hC.trans (hgp _ _ (by omega))
  have hAuxLeGSum : baseSubmodule ≤ g * G' + g ^ (3 * exponent18) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact hTPowLeG _ (by rw [hMZeroDef]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right hNLeG hGPrimeNonneg, mul_le_mul_of_nonneg_left h1 hBetaNonneg]
  set Z := β * G' with hDataZ
  set w := g ^ (6 * exponent18 + 31) with hw
  have hw1 : 1 ≤ w := hOneLeGPow _
  have hGLeW : g ≤ w := by simpa using hgp 1 (6 * exponent18 + 31) (by omega)
  have hGLeZ : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right hOneLeBeta hGPrimeNonneg; rw [one_mul] at this; rw [hDataZ]; exact this
  have hBetaLeZ : β ≤ Z := by rw [hDataZ]; exact le_mul_of_one_le_right hBetaNonneg hOneLeG8
  set I := 2 * baseSubmodule + 2 * B₁ + 100 * supportedSet * upperThreshold * Real.log logArgument + B₂ + 3 with hI
  have hThreeLeI : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul hGLeW hGLeZ hGPrimeNonneg (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul hBetaLeZ hGLeW hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have hGTripleOffsetPowLeW : g ^ (3 * exponent18) ≤ w := hgp _ _ (by omega)
    have hGCubeLeW : g ^ 3 ≤ w := hgp _ _ (by omega)
    have hWLeWMulZ : w ≤ w * Z := le_mul_of_one_le_right (by linarith) hOneLeBetaMulGPrime
    have hOneLeWMulZ : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 hOneLeBetaMulGPrime
    rw [hI]; linarith
  set Y := 100 * supportedSet * (22 * upperThreshold + 56) * I * (T ^ k) ^ 20 with hY
  have hOneLeY : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * supportedSet := by linarith
    have a2 : 1 ≤ 22 * upperThreshold + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) hOneLeTPowKPowTwenty
  have hYLeGPowMulZ : Y ≤ g ^ (9 * exponent18 + 59) * Z := by
    have a1 : 100 * supportedSet ≤ g * g := mul_le_mul hHundredLeG2 hWLeG hDNonneg hg0
    have a2 : 22 * upperThreshold + 56 ≤ 78 * g ^ (3 * exponent18 + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * exponent18 + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * exponent18 + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * exponent18 + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul hHundredLeG2 hHundredLeG2 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * exponent18 + 59) * Z := by rw [hw]; ring
  have hLogYLeGPow : Real.log Y ≤ g ^ (9 * exponent18 + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have hLogGNonneg2 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * exponent18 + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * exponent18 + 59) * Z) := Real.log_le_log (by linarith) hYLeGPowMulZ
      _ = ((9 * exponent18 + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * exponent18 + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * exponent18 + 61) := by
          have e1 : g ^ (9 * exponent18 + 61) = g ^ (9 * exponent18 + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * exponent18 + 59) * g := le_mul_of_one_le_left hg0 (hOneLeGPow _)
          have hGPowGMulTwoLeMulG := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * exponent18 + 59) * g)
          linarith
  have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hOneLeY
  have hD : 100 * supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log Y ^ 2 ≤ g ^ (21 * exponent18 + 131) := by
    have a1 : supportedSet ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ hDNonneg hWLeG 3
    have a2 : 22 * upperThreshold + 56 ≤ 78 * g ^ (3 * exponent18 + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * exponent18 + 61)) ^ 2 := pow_le_pow_left₀ hLogYNonneg hLogYLeGPow 2
    calc 100 * supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * exponent18 + 4)) * (g ^ (9 * exponent18 + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * exponent18 + 130) := by ring
      _ ≤ g * g ^ (21 * exponent18 + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * exponent18 + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (exponent18 + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have hOneLeMZero : 1 ≤ M0 := by omega
  have hExponentProductLeC : (M0 + 1) * (21 * exponent18 + 132) ≤ c := by
    have e : 1000 * (exponent18 + 2) * (k + 2) * (c₁ + 2) = 1000 * (exponent18 + 2) * M0 := by rw [hMZeroDef]; ring
    rw [e] at hc
    exact succ_mul_linear_le_of_large_bound hOneLeMZero hc
  have hfin : g ^ (21 * exponent18 + 132) ≤ β := by
    have h : (g ^ (21 * exponent18 + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * exponent18 + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * exponent18 + 132)) * (R ^ c) ^ (21 * exponent18 + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * exponent18 + 132)) * β ^ (21 * exponent18 + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * exponent18 + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ hOneLeBeta hExponentProductLeC
    exact (pow_le_pow_iff_left₀ (by positivity) hBetaNonneg hc0).1 h
  have h4 : 4 * g ^ (21 * exponent18 + 131) ≤ g ^ (21 * exponent18 + 132) := by
    have e : g ^ (21 * exponent18 + 132) = g ^ (21 * exponent18 + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * exponent18 + 131))
    linarith
  have hBetaLeNMulBeta : β ≤ N * β := le_mul_of_one_le_left hBetaNonneg hN1
  linarith

end ZeroEstimates.Field.Quantitative2.ParameterAssembly2
