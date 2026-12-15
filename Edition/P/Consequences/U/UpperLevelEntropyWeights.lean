/- Reading edition
Bounds binary entropy by weighted logarithmic losses and combines separate probability
regimes to choose two weights satisfying a uniform tail estimate.
-/

module
public import P.Consequences.C.ConditionalIntegerTailDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.UpperLevelWeights
open Real IntegerTailDefinitions

theorem entropy_gap_le_neg_log_sum {c b q : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hq : 0 < q) (hqLtOne2 : q < 1) :
    negMulLog c + negMulLog b - negMulLog (c + b) ≤ c * -Real.log q + b * -Real.log (1 - q) := by
  have hlq : Real.log q < 0 := Real.log_neg hq hqLtOne2
  have hLogNeg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [negMulLog_zero, zero_add, sub_self, zero_mul]
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [negMulLog_zero, add_zero, sub_self, zero_mul]
    nlinarith
  have hcb : 0 < c + b := by linarith
  have hq' : 0 < 1 - q := by linarith
  have h1 : Real.log (q * (c + b) / c) ≤ q * (c + b) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) * (c + b) / b) ≤ (1 - q) * (c + b) / b - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_mul hq.ne' hcb.ne'] at h1
  rw [Real.log_div (by positivity) hb'.ne', Real.log_mul hq'.ne' hcb.ne'] at h2
  have e1 : c * (q * (c + b) / c - 1) = q * (c + b) - c := by field_simp
  have e2 : b * ((1 - q) * (c + b) / b - 1) = (1 - q) * (c + b) - b := by field_simp
  have m1 := mul_le_mul_of_nonneg_left h1 hc
  have hMulLe := mul_le_mul_of_nonneg_left h2 hb
  simp only [negMulLog]
  nlinarith [m1, hMulLe, e1, e2]

private lemma neg_log_one_sub_le_two_mul2 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hInvLeTwo : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith

private lemma mul_neg_log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith

private lemma exists_log_cost_le_tail_weight_add {om s P : ℝ} (hOmPos : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * tailWeight P + δ := by
  have hLogNonpos : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hsLeOne : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := neg_log_one_sub_le_two_mul2 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := neg_log_one_sub_le_two_mul2 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := mul_neg_log_le_two_mul_sqrt (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have hMulLe78 : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hCompAux3
    have hSumLeOm : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right hSumLeOm hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma exists_log_cost_bound_of_prob_lt_threshold {om s P : ℝ} (hOmPos : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hLogSLe10 : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
  have hLogNonpos : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hsLeOne : s ≤ 1 := by linarith
  refine ⟨om, hOmPos, by linarith, ?_⟩
  have h1 := neg_log_one_sub_le_two_mul2 hOmPos.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (hLogSLe10.trans' h3.le) hOmPos.le
          rwa [← mul_assoc, mul_one_div_cancel hOmPos.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have hMulLe78 : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have hSumLeOm := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have hRingEq1 : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have hRingEq2 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have hTermNonneg30 : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, hRingEq2]
  linarith

private lemma exists_log_cost_bound_of_threshold_le_prob {om s P : ℝ} (hOmPos : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hwLe8 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
  have hLogNonpos : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hsLeOne : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have hXiPos : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have hXiLeThreeS : ξ ≤ 3 * s := by rw [hξ]; linarith
  have hXiLeOm : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div hXiPos.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have hSqrtFact := mul_neg_log_le_two_mul_sqrt hXiPos
  have hSqrtXiLe : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have hLogDiffNonneg : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log hXiPos (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have hProdLe : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) hLogDiffNonneg (by positivity)
  have hProdLeSqrt : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left hSqrtFact hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have hPLogLe : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have hSumLeOm2 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have hMulSumLe := mul_le_mul_of_nonneg_left hSumLeOm2 hP
  have hDistrib : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have hOmWNonneg2 : 0 ≤ om * w := by positivity
  have hOmEntNonneg : 0 ≤ om * (P * -Real.log P) := by positivity
  have hPOmNonneg : 0 ≤ P * om := by positivity
  have hRingSplit : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, hRingSplit]
  linarith

theorem exists_upper_level_weights (ε : ℝ) (hε : 0 < ε) (hEpsLe15 : ε ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
    ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
        3 * ε / 256 * (tailWeight P + w) + δ := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  have hOmPos : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have hLogSLe10 : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have hsLeOmega : s ≤ om / 16384 := by nlinarith
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw hwLe8 hδ
  have hLogNonpos : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, htRange, htBound, htBound2⟩ := exists_log_cost_le_tail_weight_add hOmPos hom1 hs0 hs1 hsLeOmega hP hP1 hδ
  obtain ⟨q, hqPos, hqLtOne2, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact exists_log_cost_bound_of_prob_lt_threshold hOmPos hom1 hs0 hs1 hsLeOmega hP hP1 hw hLogSLe10 hPs
    · exact exists_log_cost_bound_of_threshold_le_prob hOmPos hom1 hs0 hs1 hsLeOmega hP hP1 hw hwLe8 hPs
  refine ⟨t, q, htRange, htBound, hqPos, hqLtOne2, ?_⟩
  have hTailNonneg : 0 ≤ tailWeight P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have hTermNonneg30 : 0 ≤ om * tailWeight P := by positivity
  have hOmWNonneg : 0 ≤ om * w := by positivity
  linarith

end ArithmeticResults.SumProduct2.UpperLevelWeights
