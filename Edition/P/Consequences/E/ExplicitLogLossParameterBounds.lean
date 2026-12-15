/- Reading edition
Constructs parameters controlling a weighted logarithmic loss, proves monotonicity in the
tail threshold, and gives an explicit lower bound for an admissible threshold.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.U.UpperLevelEntropyWeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Real IntegerTailDefinitions UpperLevelWeights

def LogLossBound (ε θ : ℝ) : Prop :=
  ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
    2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (tailWeight P + w) + δ

theorem LogLossBound.mono {ε θ θ' : ℝ} (h : LogLossBound ε θ) (hThetaCondition : θ' ≤ θ) : LogLossBound ε θ' := by
  intro P w δ hP hP1 hw hwAux11 hδ
  obtain ⟨t, q, hPos12, htLower, hqPos2, hqLower, hb⟩ := h P w δ hP hP1 hw (hwAux11.trans hThetaCondition) hδ
  refine ⟨t, q, hPos12, htLower, hqPos2, hqLower, le_trans ?_ hb⟩
  have h1 : 0 ≤ -Real.log t := by have := Real.log_nonpos hPos12.le htLower.le; linarith
  have h2 : 0 ≤ -Real.log (1 - q) := by have := Real.log_nonpos (by linarith) (by linarith : 1 - q ≤ 1); linarith
  have h3 : 2 * θ' * P * -Real.log t ≤ 2 * θ * P * -Real.log t := by gcongr
  have h4 : (2 * θ' * P + w) * -Real.log (1 - q) ≤ (2 * θ * P + w) * -Real.log (1 - q) := by gcongr
  linarith

private lemma neg_log_one_sub_le_two_mul3 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hWitness : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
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

private lemma exists_first_log_loss_parameter {om s P : ℝ} (eq_zero_of_vanishing : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * tailWeight P + δ := by
  have hLogP : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hSupport7 : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := neg_log_one_sub_le_two_mul3 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := neg_log_one_sub_le_two_mul3 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := mul_neg_log_le_two_mul_sqrt (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have h6 : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hCompAux3
    have hAuxBound : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right hAuxBound hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma exists_second_parameter_of_prob_lt {om s P : ℝ} (eq_zero_of_vanishing : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hSqrtLe4 : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
  have hLogP : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hSupport7 : s ≤ 1 := by linarith
  refine ⟨om, eq_zero_of_vanishing, by linarith, ?_⟩
  have h1 := neg_log_one_sub_le_two_mul3 eq_zero_of_vanishing.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (hSqrtLe4.trans' h3.le) eq_zero_of_vanishing.le
          rwa [← mul_assoc, mul_one_div_cancel eq_zero_of_vanishing.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have h6 : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have hAuxBound := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have e3 : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have hEstimate12 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have hGrowth : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, hEstimate12]
  linarith

private lemma exists_second_parameter_of_prob_ge {om s P : ℝ} (eq_zero_of_vanishing : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hsLeOmega : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hwAux11 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
  have hLogP : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hSupport7 : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have hXiNeZero : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have hXi5 : ξ ≤ 3 * s := by rw [hξ]; linarith
  have hXi4 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div hXiNeZero.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have routing_lower_bound := mul_neg_log_le_two_mul_sqrt hXiNeZero
  have routing_index_count_le_two_pow_T : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have hLogBound2 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log hXiNeZero (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have k1_2 : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) hLogBound2 (by positivity)
  have k2 : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left routing_lower_bound hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have hLower8 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have hFirstTerm : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have hMulLe18 := mul_le_mul_of_nonneg_left hFirstTerm hP
  have hLeMulL : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have hMulLe19 : 0 ≤ om * w := by positivity
  have hMulBound7 : 0 ≤ om * (P * -Real.log P) := by positivity
  have base_nine_dominates_ack_nine : 0 ≤ P * om := by positivity
  have hRelBound : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, hRelBound]
  linarith

theorem explicit_log_loss_threshold_spec (ε : ℝ) (hε : 0 < ε) (hLeOne : ε ≤ 1) :
    0 < (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ∧
      (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ≤ 1 / 4 ∧
      LogLossBound ε ((min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2) := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  rw [← hom]
  have eq_zero_of_vanishing : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have hSqrtLe4 : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have hsLeOmega : s ≤ om / 16384 := by nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw hwAux11 hδ
  have hLogP : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : tailWeight P = P + P * -Real.log P := by unfold tailWeight; ring
  have hCompAux3 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, hPos12, htLower, htBound5⟩ := exists_first_log_loss_parameter eq_zero_of_vanishing hom1 hs0 hs1 hsLeOmega hP hP1 hδ
  obtain ⟨q, hqPos2, hqLower, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * tailWeight P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact exists_second_parameter_of_prob_lt eq_zero_of_vanishing hom1 hs0 hs1 hsLeOmega hP hP1 hw hSqrtLe4 hPs
    · exact exists_second_parameter_of_prob_ge eq_zero_of_vanishing hom1 hs0 hs1 hsLeOmega hP hP1 hw hwAux11 hPs
  refine ⟨t, q, hPos12, htLower, hqPos2, hqLower, ?_⟩
  have hPhiNonneg : 0 ≤ tailWeight P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have hGrowth : 0 ≤ om * tailWeight P := by positivity
  have hAux2 : 0 ≤ om * w := by positivity
  linarith


theorem dyadic_le_explicit_log_loss_threshold (s : ℕ) (ε : ℝ) (hLeOne : ε ≤ 1) (hScale28 : 1 ≤ ε * s) :
    1 / 2 ^ (5000 * s ^ 2) ≤ (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hOneLeS : 1 ≤ s := by exact_mod_cast hs1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2500 * s ^ 2 := ⟨_, rfl⟩
  have hN' : (N : ℝ) = 2500 * (s : ℝ) ^ 2 := by rw [hN]; push_cast; ring
  have hsq : (1 : ℝ) / 2 ^ (5000 * s ^ 2) = (1 / 2 ^ N) ^ 2 := by
    rw [hN, div_pow, one_pow, ← pow_mul]; ring_nf
  rw [hsq]
  apply pow_le_pow_left₀ (by positivity)
  apply le_min
  · have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) ≤ (ε / 256) ^ 2 / 64 := by
      have e : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) = (1 / (s : ℝ) / 256) ^ 2 / 64 := by
        field_simp; norm_num
      rw [e]
      gcongr
    have h2n : 2 ^ 22 * s ^ 2 ≤ 2 ^ N := by
      have hSqrtLe4 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hOneLeS
      have hle : 22 + s ^ 2 ≤ N := by rw [hN]; linarith
      calc 2 ^ 22 * s ^ 2 ≤ 2 ^ 22 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (22 + s ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : (2 : ℝ) ^ 22 * (s : ℝ) ^ 2 ≤ 2 ^ N := by exact_mod_cast h2n
    calc (1 : ℝ) / 2 ^ N ≤ 1 / (2 ^ 22 * (s : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h2
      _ ≤ _ := h1
  · have eq_zero_of_vanishing : 0 < ε / 256 := by positivity
    have hL : Real.log (ε / 256) ≤    0 := Real.log_nonpos eq_zero_of_vanishing.le (by linarith)
    have hinv : 1 / (ε / 256) ≤ 256   * s := by
      rw [div_le_iff₀ eq_zero_of_vanishing]; nlinarith
    have hProdBound : Real.log (ε / 256) + Real.log (256 * s) = Real.log (ε * s) := by
      rw [← Real.log_mul eq_zero_of_vanishing.ne' (by positivity)]; congr 1; ring
    have hpos : 0 ≤ Real.log (ε * s)  := Real.log_nonneg hScale28
    have hNineBound2 : 256 * s ≤ 2 ^ (9 * s) := by
      calc 256 * s ≤ 2 ^ 8 * 2 ^ s    := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (8 + s) := (pow_add   _ _ _).symm
        _ ≤ 2 ^ (9 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hGrowth : (256 : ℝ) * s ≤ 2 ^ (9 * s) := by exact_mod_cast hNineBound2
    have hlog : Real.log (256 * s) ≤ 9 * s * Real.log 2 := by
      calc Real.log (256 * s) ≤ Real.log (2 ^ (9 * s)) := Real.log_le_log (by positivity) hGrowth
        _ = 9 * s * Real.log 2 := by  rw [Real.log_pow]; push_cast; ring
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hA : 256 * (s : ℝ) * Real.log (ε / 256) ≤ (1 / (ε / 256)) * Real.log (ε / 256) :=
      mul_le_mul_of_nonpos_right hinv hL
    have hB : 256 * (s : ℝ) * (-(9    * s * Real.log 2)) ≤ 256 * (s : ℝ) * Real.log (ε / 256) :=
      mul_le_mul_of_nonneg_left (by   linarith) (by positivity)
    have hC : 0 ≤ (s : ℝ) ^ 2 * Real.log 2 := by positivity
    have hExp : (1 : ℝ) / 2 ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [hExp, Real.exp_le_exp, hN']
    nlinarith

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
