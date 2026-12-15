/- Reading edition
Derives two lower bounds on a prime from polynomial and exponential scale inequalities on
the depth, node count, support height, and error parameters.
-/

module
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.LargePrimeThresholds

theorem scale_error_bounds_le_prime {c n k : ℕ} {T G σ' hi coords4 η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (hTLeG : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (hHiPos : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (hNormDzLe : coords4 ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (hLambdaLe8 : Λ ≤ Y ^ 2) (hYNonneg : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (coords4 + η + (σ' + hi) * δ₁)) ≤ p := by
  have hTNonneg : (0 : ℝ) ≤ T := by linarith
  have hSigmaPrimeNonneg : (0 : ℝ) ≤ σ' := by linarith
  have hNCastNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hKCastNonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTLeG hTNonneg) hSigmaPrimeNonneg
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have hSigmaTSqSixthLeLambda : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have hSigmaTSqCubeLeY : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have hSigmaTSqCubeNonneg : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have hSigmaTSqCubeEq : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have hSigmaLeCube : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 hSigmaPrimeNonneg
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have hSigmaTSixthLe : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right hSigmaLeCube (by positivity)
  have hHundredTLeTSq : 100 * T ≤ T ^ 2 := by nlinarith
  have hHundredLeTSq : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have hScaledSigmaTFourthLe : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left hHundredLeTSq (by positivity)
  have hT6Eq : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have hFiftySigmaTFourthLe : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have hKSigmaLeTSigma : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk hSigmaPrimeNonneg
  have hHiLeQuarter : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hNCastNonneg hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 hHiLeQuarter hHiPos (by positivity)
    have hTwiceSigmaCubeLe : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hSigmaCubeMulT : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have hQuarterProductExpand : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have hFactorSixteen : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [hFactorSixteen]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have hHiMulTLe : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right hHiLeQuarter hTNonneg
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hSigmaHundredLe : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT hSigmaPrimeNonneg
    have hDefectLe : coords4 ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [hNormDzLe]
    have hX : coords4 + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq hTNonneg
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (coords4 + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (coords4 + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end ZetaTheory.IsAdmissibleZeta.LargePrimeThresholds
