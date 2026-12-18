/- Reading edition
From CanonicalScaleConditions, derives bounds on t, S.lam, J^(1/10) and exp(-t),
then sets w = J^(1/20) to prove (canonicalParameters S b J t Q).ScaleInequalities.
-/

import P.ExplicitBounds.S.ScaleParameterInequalities

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace CanonicalScaleConditions
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {S : PrimeFrameData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem twentieth_root_pow {J : ℝ} (hJGeZero : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJGeZero]
  ring_nf

private theorem pow_le_of_pow_two_hundred_le {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem mul_pow_le_of_pow_two_hundred_le {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := pow_le_of_pow_two_hundred_le hq (by         omega) ht

private theorem two_mul_le_two_mul_sq {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem neg_sq_le_twenty_mul_neg {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem linear_sub_sq_le_twenty_mul_neg {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem sq_add_eleven_mul_le_cube {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem two_lt_sq_of_twenty_le {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem base_scale_and_exp_bounds (h : CanonicalScaleConditions S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.Q_lower_bound
  have hLarge3 : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.t_lower_bound
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.largeScaleConditions.hbLarge
  have hLamLowerBound : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have hLamLeTPowSucc : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) hOneLeT4]
  have hTPowLeJTenth : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.largeScaleConditions.hPowB
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have hJPos : 0 < J := by linarith [h.largeScaleConditions.hJLarge]
  refine ⟨hLarge3, (pow_le_pow_right₀ hOneLeT4 hb).trans hLamLowerBound, ?_, hTPowLeJTenth, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := hTPowLeJTenth
  · rw [Real.exp_neg]
    exact inv_anti₀ hJPos ((Real.exp_log hJPos).symm.le.trans (Real.exp_le_exp.2 h.largeScaleConditions.hLogJLeT))

theorem numerical_bounds (h : CanonicalScaleConditions S b C J t Q) : (canonicalParameters S b J t Q).ScaleInequalities := by
  obtain ⟨hLarge3, hLamLowerBound, hLamProductLeWSq, hTPowLeWSq, hExpNegTLeInvJ⟩ := h.base_scale_and_exp_bounds
  have hTwentyLeJ : (20 : ℝ) ≤ J := h.largeScaleConditions.hJLarge
  have hJNonneg : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [twentieth_root_pow hJNonneg]; norm_num
  have hQuarterPowEq : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [twentieth_root_pow hJNonneg]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [twentieth_root_pow hJNonneg]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [twentieth_root_pow hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hJTwentiethPowEq : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [twentieth_root_pow hJNonneg]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJNonneg _
  have hQuarterRootScaleLe : (S.quarterRootScale : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.quarterRootScale]; exact Nat.floor_le (Real.rpow_nonneg hJNonneg _)
  rw [hu] at hTPowLeWSq hLamProductLeWSq
  rw [hQuarterPowEq] at hQuarterRootScaleLe
  generalize J ^ (1 / 20 : ℝ) = w at hu hQuarterPowEq hD hpi hJTwentiethPowEq hw0 hQuarterRootScaleLe hTPowLeWSq hLamProductLeWSq
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.Q_lower_bound
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.t_lower_bound
  have hOneLeT4 : 1 ≤ t := by linarith
  have hTNonneg : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.largeScaleConditions.hbLarge
  have hTFiftyLeWSq : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ hOneLeT4 (by omega)).trans hTPowLeWSq
  have hTLeW : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ hOneLeT4 (by norm_num)).trans hTFiftyLeWSq
    exact (pow_le_pow_iff_left₀ hTNonneg hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := hOneLeT4.trans hTLeW
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => hTLeW.trans (le_self_pow₀ hw1 hk)
  have hLamNonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamLeWSq : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right hLamNonneg (one_le_pow₀ hOneLeT4)).trans hLamProductLeWSq
  have hQSixtyLeJ : (Q : ℝ) ^ 60 ≤ J := by
    rw [hJTwentiethPowEq]; exact (pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.degreeEstimateConstant ≤ t ^ 2 := h.num.degreeEstimateConstant
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have hInvJSqMulPow : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have hTFourthLeJ : t ^ 4 ≤ J := by
    rw [hJTwentiethPowEq]
    exact (pow_le_pow_left₀ hTNonneg hTLeW 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { Q_lower_bound := h.Q_lower_bound
      n_pos := h.n_pos
      n_le_Q := h.n_le_Q
      Q_pow_sixty_le_J := hQSixtyLeJ
      Q_pow_sixty_le_lambdaScale := ((pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht).trans
        (le_self_pow₀ hOneLeT4 (by norm_num))).trans hLamLowerBound
      kappaBounds := ?_
      frameApproximationBounds := ?_
      trace := ?_
      degreeEstimate_bound := ?_
      low := ?_
      budgetBounds := ?_
      cardLarge := ?_
      pi_lower_bounds := ?_
      scaleWidthBound := ?_
      sizesMem := ?_
      parameter_bounds := ?_
      nodes := ?_ }
  · obtain ⟨boundExponent, hKAddTwo, -, hExponentBound⟩ := h.num.kappaBounds
    exact ⟨boundExponent, hKAddTwo, hExponentBound⟩
  ·
    change 0 ≤ S.frameApproximationError ∧ S.frameApproximationError * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.frameApproximationError
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.n_le_Q
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, two_mul_le_two_mul_sq hn hOneLeQ⟩
    have hTwiceQPowLeTSq : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (mul_pow_le_of_pow_two_hundred_le (by linarith) hOneLeQ (by norm_num) ht).trans (le_self_pow₀ hOneLeT4 two_ne_zero)
    calc S.frameApproximationError * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.stepApproximationError ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold PrimeFrameData.stepApproximationError
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (mul_pow_le_of_pow_two_hundred_le (by linarith) hOneLeQ (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.quarterRootScale : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hJTwentiethPowEq, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (hQSixtyLeJ.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have hTwiceQPowLeT : 2 * (Q : ℝ) ^ 60 ≤ t := mul_pow_le_of_pow_two_hundred_le (by linarith) hOneLeQ (by norm_num) ht
    calc 2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.degreeEstimateConstant *
        (S.quarterRootScale : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ hTNonneg hTLeW 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hJTwentiethPowEq]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.quarterRootScale ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.cutoffAt ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.quarterRootScale, hQuarterPowEq]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.cutoffAt]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [hJTwentiethPowEq]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ hLamLeWSq
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.degreeErrorBudget ∧ S.degreeErrorBudget ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ hTNonneg hTLeW 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [hJTwentiethPowEq]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have hDegreeErrorBudgetEq : S.degreeErrorBudget = 4 * (J ^ 3 + S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold PrimeFrameData.degreeErrorBudget; rw [h.num.cutoffAt, hη]
    rw [hDegreeErrorBudgetEq, hη, hInvJSqMulPow]
    have hDegreeConstNonneg : 0 ≤ S.degreeEstimateConstant := S.degreeEstimates.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), hInvJSqMulPow]
      calc 4 * (J ^ 3 + S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hQSixtyLeJ).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.candidatePrimes.card
    have hcard : J ^ 9 / 2 ≤ S.candidatePrimes.card := h.num.cardLower
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact two_lt_sq_of_twenty_le hTwentyLeJ
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.candidatePrimes.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.logPrimeUpperBound - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hExpLeInvPow : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← hJTwentiethPowEq, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have hQPowLeWPow : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact neg_sq_le_twenty_mul_neg (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.logPrimeUpperBound]
      exact linear_sub_sq_le_twenty_mul_neg h.largeScaleConditions.htLarge.2.1 hTNonneg
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.logPrimeUpperBound ∧ t ^ 2 + S.logPrimeUpperBound ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ initialChainSize J t Q ∧
        initialChainSize J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have hTSqAddLeCube : t ^ 2 + 11 * t ≤ t ^ 3 := sq_add_eleven_mul_le_cube hLarge3
    refine ⟨sq_nonneg t, by rw [h.num.logPrimeUpperBound]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.logPrimeUpperBound, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := hTFourthLeJ
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := mul_pow_le_of_pow_two_hundred_le (by linarith) hOneLeQ (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ hOneLeT4 two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := hTFourthLeJ
      unfold initialChainSize
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      initialChainSize J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hP
    obtain ⟨p1, p2⟩ := h.num.primesInWindow P hP
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hLamLeJ : (S.lam : ℝ) ≤ J := by
      rw [hJTwentiethPowEq]; exact hLamLeWSq.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have hQPowLeT : (Q : ℝ) ^ 122 ≤ t := pow_le_of_pow_two_hundred_le hOneLeQ (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.Q_lower_bound; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ hOneLeT4 (by omega)
        _ ≤ w ^ 2 := hTPowLeWSq
    · push_cast
      rw [hD, hJTwentiethPowEq]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact hQPowLeT.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end CanonicalScaleConditions

end ArithBounds.PrimeFrameApproximation
