/- Reading edition
Proves log and size inequalities, shows truncating or averaging weights by a constant
preserves admissibility and commutes with bounded steps, and bounds box cardinalities
logarithmically.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TruncationLemmas2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility
theorem exists_nat_ge_with_log_bounds {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have hMPos : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr hMPos, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one hMPos.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hMPos
    have hLogMLe : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hMPos.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem hundred_mul_log_le_half {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (hSqLe20 : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huSq : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have hsLeU : s ≤ u := by
    have := Real.sqrt_le_sqrt hSqLe20
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have hLogS1Eq : Real.log S₁ = 2 * Real.log u := by
    rw [← huSq, Real.log_pow]; push_cast; ring
  have hLogTwo := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hLogUNonneg : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hLogULe : 400 * Real.log u ≤ u := by linarith
  rw [hLogS1Eq]
  nlinarith [mul_le_mul_of_nonneg_right hsLeU hLogUNonneg, mul_le_mul_of_nonneg_left hLogULe hu0]

theorem entropy_term_le_hundred_log {S₁ deltaR s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ deltaR) (hδ1 : deltaR ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / deltaR)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have hOneLeLogS1 : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLogSLe : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have hLogDeltaLower : -Real.log S₁ ≤ Real.log deltaR := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have hLogDiv : Real.log (s / deltaR) = Real.log s - Real.log deltaR := Real.log_div hs0.ne' hDeltaRPos.ne'
  have hOnePlusLogNonneg : 0 ≤ 1 + Real.log (s / deltaR) := by
    have h1 : 1 ≤ s / deltaR := (one_le_div hDeltaRPos).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have hOnePlusLogLe : 1 + Real.log (s / deltaR) ≤ 1 + 2 * Real.log S₁ := by rw [hLogDiv]; linarith
  have h1 : θ * (s * (1 + Real.log (s / deltaR))) ≤ s * (1 + Real.log (s / deltaR)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le hOnePlusLogNonneg) hθ
    · have : θ * (s * (1 + Real.log (s / deltaR))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le hOnePlusLogNonneg)
      linarith [mul_nonneg hs0.le hOnePlusLogNonneg]
  have h2 : s * (1 + Real.log (s / deltaR)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left hOnePlusLogLe hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le hOneLeLogS1
  have e : 20 * θ * s * (1 + Real.log (s / deltaR)) = 20 * (θ * (s * (1 + Real.log (s / deltaR)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have hMulAssoc : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, hMulAssoc]
  linarith

theorem withinBounds_min_const {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hWithinBounds5 : P.withinBounds m k₀ k₁) :
    WeightSystem.withinBounds (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hWithinBounds5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k hNonzero
    apply h4 j k
    intro h0
    apply hNonzero
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem withinBounds_half_add_min {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hWithinBounds5 : P.withinBounds m k₀ k₁) :
    WeightSystem.withinBounds (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hWithinBounds5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k hNonzero
    apply h4 j k
    intro h0
    apply hNonzero
    simp [h0]

theorem toBoundedStep_sub_const (P : WeightSystem) (h η : ℝ) (θ : ℝ≥0) :
    WeightSystem.toBoundedStep (fun j k => P j k - θ) h η = fun j μ => P.toBoundedStep h η j μ - θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem toBoundedStep_min_const (P : WeightSystem) (h η : ℝ) (θ : ℝ≥0) :
    WeightSystem.toBoundedStep (fun j k => min (P j k) θ) h η = fun j μ => min (P.toBoundedStep h η j μ) θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem toBoundedStep_half_add_min (P : WeightSystem) (h η : ℝ) (θ : ℝ≥0) :
    WeightSystem.toBoundedStep (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + fun j μ => min (P.toBoundedStep h η j μ) θ) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem low_digit_sum_mono2 {sc : InfiniteDepthScaling} (hOneLeT5 : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : PrimePowerApproximation.lowDigitSum sc i ≤ PrimePowerApproximation.lowDigitSum sc j := by
  unfold PrimePowerApproximation.lowDigitSum
  apply Real.rpow_le_rpow_of_exponent_le hOneLeT5
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem log_card_box_le {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (ZetaTheory.WeightedStepFiberCompatibility.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [ZetaTheory.WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem lowDigitSum_three_add_one_le_five {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : PrimePowerApproximation.lowDigitSum sc 3 + PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have h13 : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 3 := low_digit_sum_mono2 hOneLeT5 (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have hXPow : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
    by_contra hAuxBound15
    have hlt : x < 2 := lt_of_not_ge hAuxBound15
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ hOneLeT5 (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := hXPow.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have hDigitSumEq : PrimePowerApproximation.lowDigitSum sc 5 = x * PrimePowerApproximation.lowDigitSum sc 3 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [hx, ← Real.rpow_add hTPos]
    norm_num
  have h3 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  rw [hDigitSumEq]
  nlinarith

end ZetaTheory.TruncationLemmas2
