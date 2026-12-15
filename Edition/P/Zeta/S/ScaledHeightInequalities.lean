/- Reading edition
Rewrites T^(k/10⁵) as the k-th power of T^(1/10⁵), and states uniform scaled height
inequalities bounding weighted defects and error terms under admissibility and size
hypotheses on Θ, N and T.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.E.EnergyBudgetInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ScaledHeight

open ZeroEstimates

theorem rpow_div_eq_pow_root {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem exists_constants_for_defect_bounds : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ bound12 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    bound12 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨threshold3, hce⟩ := admissibleDefect_scale_consequences 20
  refine ⟨threshold3, 20, 1000, by norm_num, fun ce hCeLower => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce hCeLower
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x bound12 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 hDBound hoNonneg hole hε0 hEpsilonBound hLambdaNonneg hLambdaBound hex hNormY he hThetaN hNLeTRoot hW
  obtain ⟨-, -, hTLeH, hHLeLo, hLoLeY, -, -, -, hThetaTwentyLeQ, hTPowLeH⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTNonneg : (0 : ℝ) ≤ sc.T := hTPos.le
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hTPowLeH
  have hHPos : (0 : ℝ) < h := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.step.ge
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hHundredLeScale : (100 : ℝ) ≤ bound12 := hS.hScaleLower5
  have hScaleBoundLeTheta2 : bound12 ≤ Θ := hS.hScaleBoundLeTheta
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.hNBound5
  have hnNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have hTwiceCardSigmaLeTheta : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have hEtaPos : 0 < η := hS.etaPos
  have hEtaUpper : η ≤ 1 / 10000 := hS.step.scaleEta_pos_le_one
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLogHT : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul hHPos.ne' hTPos.ne'
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hLogHTLeScaleBound : Real.log (h * sc.T) ≤ bound12 := hS.hT
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := by rw [hLogHT]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 hLogHTNonneg).trans hS.hLogHTLeN
  have hScaledLogHTNonneg : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) hLogHTNonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at hThetaTwentyLeQ
  have hTRpowEqQPow : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact rpow_div_eq_pow_root hTNonneg k a ha
  have hqNonneg : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg hTNonneg _
  have hTEqQPow : sc.T = q ^ 100000 := by
    rw [← hTRpowEqQPow 100000 1 (by norm_num), Real.rpow_one]
  have hTenPowFortyLeQ : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 20
      _ ≤ q := hThetaTwentyLeQ
  have hOneLeQ : (1 : ℝ) ≤ q := le_trans (by norm_num) hTenPowFortyLeQ
  have hqPos : (0 : ℝ) < q := by linarith
  have hqPowMono : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ hOneLeQ hij
  have hThetaPowMono : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ hOneLeTheta hij
  have hqLeT : q ≤ sc.T := by rw [hTEqQPow]; exact le_self_pow₀ hOneLeQ (by norm_num)
  have hThetaPowLeQ : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (hThetaPowMono i 20 hi).trans hThetaTwentyLeQ
  have hThetaLeQ : Θ ≤ q := by simpa using hThetaPowLeQ 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ hOneLeTheta).trans hThetaN
  have hNLeQPowFifty : (N : ℝ) ≤ q ^ 50 := hNLeTRoot.trans (le_of_eq (hTRpowEqQPow 50 (1 / 2000) (by norm_num)))
  have hSqrtNNonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hOneLeSqrtN : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have hSqrtNLeQPow : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert hNLeQPowFifty using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg hqNonneg _)
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := hTLeH.trans (hHLeLo.trans hLoLeY)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) hTenPowFortyLeQ
    linarith
  have hLogYLower : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hnLogYLeScaleBound : (sc.n : ℝ) * Real.log sc.Y ≤ bound12 := hS.hSymm
  have hnLogTwoLe : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogYLower hnNonneg
  have hnLeTheta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) hnNonneg
    linarith
  have hExLogTwoLeELogTwo : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have hELogTwoNonneg : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have hELogTwoLeTheta : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hScaleBoundLeTheta2
  have hELogTwoLower : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right hELogTwoLower (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have hEtaMulLogSqLeOne : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have hEtaNegPowBound := hS.etaLe
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at hEtaNegPowBound
    have hLogSqLeScalePow : ((e : ℝ) * Real.log 2) ^ 2 ≤ bound12 ^ 20 :=
      (pow_le_pow_left₀ hELogTwoNonneg he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (bound12 ^ 20)⁻¹ * bound12 ^ 20 :=
          mul_le_mul hEtaNegPowBound hLogSqLeScalePow (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < bound12 by linarith).ne')
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by rw [hLogHT] at hLogHTLeScaleBound; linarith
  have hFourThetaLeT : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := hThetaPowLeQ 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) hThetaNonneg
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hSumWNonneg : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have hSumWLe : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hLogSumLeFiveN : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left hLogTwoUpper.le hnNonneg
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hSumWLe hLogSumLeFiveN (add_nonneg (mul_nonneg (by positivity) (by linarith)) hScaledLogHTNonneg)
      (by positivity)) (mul_nonneg hNNonneg hHPos.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hNNonneg
  have hSqrtThetaLeTenth : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have hSqrtCardMulNUpper : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul hThetaNonneg _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right hSqrtThetaLeTenth hSqrtNNonneg
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSqrtCardMulNUpper (pow_nonneg hThetaNonneg _)) hLogTLeTheta hLogTNonneg
            (mul_nonneg (pow_nonneg hThetaNonneg _) (mul_nonneg (by linarith) hSqrtNNonneg))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have hThetaPowMulSqrtNNonneg : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg hThetaNonneg _) hSqrtNNonneg
  have hThetaCubeSqrtBound : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have hTwentyLeThetaPowTen : (20 : ℝ) ≤ Θ ^ 10 := by
      have := hThetaPowMono 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right hTwentyLeThetaPowTen (mul_nonneg (pow_nonneg hThetaNonneg 3) hSqrtNNonneg)
    linarith
  have hThetaPowSqrtLe : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (hThetaPowLeQ 13 (by norm_num)) hSqrtNLeQPow hSqrtNNonneg hqNonneg
  have hTPowMulLogLeH : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul hHPos.ne' (pow_pos hTPos 2).ne', Real.log_pow]
      push_cast
      rw [hLogHT] at hLogHTLeScaleBound
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg hTNonneg 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
      _ ≤ h := hTPowLeH
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) hnNonneg
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg hnNonneg (by linarith)
    linarith
  ·
    exact (hThetaPowMono 20 25 (by norm_num)).trans hThetaN
  ·
    rw [hTRpowEqQPow 10000 (1 / 10) (by norm_num)]
    exact hNLeQPowFifty.trans (hqPowMono 50 10000 (by norm_num))
  ·
    have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [hLogHT]; linarith
    have hLogBound28 : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this hLogTLeLogHT hLogTNonneg (by positivity)
      linarith
    have hPowLeExp : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos hTPos _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact hLogBound28
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (hPowLeExp.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have hLogBound28 : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have hPowLeExp : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos hHPos hTPos) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact hLogBound28
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (hPowLeExp.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeTheta) hOneLeSqrtN
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (hThetaPowLeQ 3 (by norm_num)) hSqrtNLeQPow hSqrtNNonneg hqNonneg
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [hTEqQPow]; exact hqPowMono 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := hDBound.trans (mul_le_mul_of_nonneg_left hThetaLeQ hHPos.le)
    have hNDUpper : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul hNLeQPowFifty hD' hD0 (pow_nonneg hqNonneg _)
    have hOneLeQPowFiftyOne : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ hOneLeQ
    have hxPow : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hqNonneg _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := hqPowMono 52 100000 (by norm_num)
    rw [hTEqQPow]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add hNDUpper (le_mul_of_one_le_right hHPos.le hOneLeQPowFiftyOne)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left hxPow hHPos.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg hTNonneg, hTRpowEqQPow 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hqPos _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hqNonneg _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact hqPowMono 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) hqNonneg
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := hqPowMono 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul hSqrtNLeQPow ho' hoNonneg (pow_nonneg hqNonneg _)
    have hHalfInvAddHalfInv : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have hInvQLeInvThetaPow : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (hThetaPowLeQ 10 (by norm_num))
    rw [one_div, hTEqQPow]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [hTEqQPow]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hqNonneg (pow_nonneg hqNonneg _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := hqPowMono 27 100000 (by norm_num)
    linarith
  ·
    have hNThetaPowLe : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul hNLeQPowFifty (hThetaPowLeQ 4 (by norm_num)) (pow_nonneg hThetaNonneg _) (pow_nonneg hqNonneg _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have hScaledQPowLeTSq : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [hTEqQPow]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hTenPowFortyLeQ) (pow_nonneg hqNonneg _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact hqPowMono _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact EnergyBudget.energy_budget_le hN1 hHPos hDBound hOneLeTheta hCardSigmaNonneg hTwiceCardSigmaLeTheta hnNonneg hnLeTheta hSumWNonneg hE hELogTwoLeTheta hε0 hEpsilonBound hEtaPos.le hEtaUpper hQ hNThetaPowLe hScaledQPowLeTSq
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hTRpowEqQPow 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have hCardMulELogTwoLeQ : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) hELogTwoLeTheta hELogTwoNonneg hThetaNonneg).trans (by simpa [sq] using hThetaPowLeQ 2 (by norm_num))
    have hNCardLogUpper : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul hNLeQPowFifty hCardMulELogTwoLeQ (mul_nonneg hCardSigmaNonneg hELogTwoNonneg) (pow_nonneg hqNonneg _)
    have hxPow : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hqNonneg _) hqNonneg)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := hqPowMono 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left hLambdaBound hNNonneg
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hThetaNonneg _)
    have hThetaPowElevenLeTwentyFive : Θ ^ 11 ≤ Θ ^ 25 := hThetaPowMono 11 25 (by norm_num)
    have hNLeNMulTheta : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right hNNonneg hOneLeTheta
    have hTwiceThetaLePowEleven : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := hThetaPowMono 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) hThetaNonneg
      linarith
    have hNTwiceThetaLeNPow : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left hTwiceThetaLePowEleven hNNonneg
    have hThetaMulPowTen : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos hOneLeT
    have hThetaLePow : Θ ≤ Θ ^ 13 := by simpa using hThetaPowMono 1 13 (by norm_num)
    have hThetaPowLeMulSqrtN : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg hThetaNonneg _) hOneLeSqrtN
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact EnergyBudget.energy_budget_rearrange hN1 hHPos hOneLeCardSigma (by linarith) hε0 hE hEtaMulLogSqLeOne hQ hTPowMulLogLeH
  ·
    rw [Real.rpow_neg hTNonneg, hTRpowEqQPow 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hqPos _) (pow_pos hqPos _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hqNonneg _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact hqPowMono _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [hTEqQPow]
    linarith

end ZetaTheory.SieveParams.Sieve.ScaledHeight
