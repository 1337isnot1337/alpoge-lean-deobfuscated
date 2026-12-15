/- Reading edition
Shows peak window indices are nonnegative and below ⌈log 2/η⌉, bounds ramp values outside
the window by the offset constant, and computes the sum of ramp values over all levels.
-/

module
public import P.Zeta.R.RampProfileElementaryBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace RampProfileBounds

theorem peakWindow_index_bounds (hN : ParameterSet h η β r k₀) {k : ℤ} (hk : isPeakWindow h η β k) :
    (0 ≤ k ∧ k < logTwoIndex η) ∧ DefectVanishesOn.overlapsBetaWindow η β k := by
  have hh := hN.h_pos; have hη := hN.etaPos; have hβ := hN.betaPos; have hβ' := hN.beta_le_one_twentieth
  obtain ⟨h1, h2⟩ := hk
  unfold scaledHeight2 at h1 h2
  unfold gridRightEndpoint at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold logTwoIndex
    rw [Int.lt_ceil]
    linarith

theorem rampProfileValue_le_offset_outside (hN : ParameterSet h η β r k₀) {k : ℤ} (hk : ¬isPeakWindow h η β k) {l : ℕ} {b : ℝ} (hNonneg6 : 0 ≤ b)
    (hb1 : b ≤ 1) : rampProfileValue h β r b (r * b) l (gridRightEndpoint h η k) ≤ segmentOffset β r := by
  have hh := hN.h_pos; have hr := hN.one_le_r; have hβ := hN.betaPos; have hβ' := hN.beta_le_one_twentieth
  have hη := hN.etaPos; have hScaleBound := hN.etaLe
  have ha := peakCenter_pos hh
  have hρ := shiftedLevelCount_pos (β := β) hr
  have hD : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hSizePos2 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hLNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hSixtyRLeBetaWeight : 60 * (r : ℝ) ≤ β * segmentDegree β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold segmentDegree
    linarith
  have hab : scaledHeight2 h * b ≤ scaledHeight2 h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (scaledHeight2 h * b) (gridRightEndpoint h η k)
  have hMinLeRight := min_le_right (scaledHeight2 h * b) (gridRightEndpoint h η k)
  have hMinExprBound : 6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 2 * gridRightEndpoint h η k ≤ 4 * scaledHeight2 h - 2 * scaledHeight2 h * β := by
    unfold isPeakWindow at hk
    rcases not_and_or.1 hk with hNotLeft | hHigh
    · push_neg at hNotLeft
      have hExpEtaLe : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : gridRightEndpoint h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold gridRightEndpoint
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hExpEtaLe (mul_pos hh (Real.exp_pos _)).le
      have hScaledExpBound : h * Real.exp (k * η) * (1 + 2 * η) ≤ scaledHeight2 h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right hNotLeft.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left hScaleBound ha.le
      have e2 : 0 ≤ scaledHeight2 h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at hHigh
      linarith
  have hMaxExprBound : 3 * scaledHeight2 h * b + max 0 (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k) ≤
      4 * scaledHeight2 h - 2 * scaledHeight2 h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have hMaxNonneg := le_max_left (0 : ℝ) (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k)
  unfold rampProfileValue segmentOffset
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k) = T at hMaxExprBound hMaxNonneg ⊢
  have e1 : T * ((segmentDegree β r : ℝ) / 2 - l) ≤ T * ((segmentDegree β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hMaxNonneg
  have e2 : (segmentDegree β r : ℝ) / 2 * (3 * scaledHeight2 h * b + T) ≤ (segmentDegree β r : ℝ) / 2 * (4 * scaledHeight2 h - 2 * scaledHeight2 h * β) :=
    mul_le_mul_of_nonneg_left hMaxExprBound (by linarith)
  have hScaledRBLeScaledR : scaledHeight2 h * r * b ≤ scaledHeight2 h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have hScaledSixtyRLe : scaledHeight2 h * (60 * r) ≤ scaledHeight2 h * (β * segmentDegree β r) := mul_le_mul_of_nonneg_left hSixtyRLeBetaWeight ha.le
  have hScaledBetaWeightNonneg : 0 ≤ scaledHeight2 h * β * segmentDegree β r := mul_nonneg (mul_nonneg ha.le hβ.le) hSizePos2
  have hN' : 3 * scaledHeight2 h * (r * b + segmentDegree β r * b / 2) + T * ((segmentDegree β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * segmentDegree β r * scaledHeight2 h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * shiftedLevelCount β r)]

theorem shellConstant_le_one (hN : ParameterSet h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r)) ≤ 1 := by
  have hρ := shiftedLevelCount_pos (β := β) hN.one_le_r
  have hCastEqWeightAddTwoR : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hSizePos2 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hProdNonneg19 := mul_nonneg hN.betaPos.le hSizePos2
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [hCastEqWeightAddTwoR]; linarith))
    _ = 1 := Real.toNNReal_one

theorem shellConstant_le_offset (hN : ParameterSet h η β r k₀) :
    (2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r) ≤ segmentOffset β r := by
  have hProdNonneg19 := mul_nonneg hN.betaPos.le (Nat.cast_nonneg (α := ℝ) (segmentDegree β r))
  unfold segmentOffset
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem withinBounds_roundingExcess (hN : ParameterSet h η β r k₀) (i : ℕ) : (DefectVanishesOn.extendedProfile3 r η k₀ i).withinBounds r k₀ (logTwoIndex η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.one_le_r; omega)
  have hE : (0 : ℤ) ≤ logTwoIndex η := by
    unfold logTwoIndex
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.etaPos.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexBound => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [DefectVanishesOn.extendedProfile3, DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [DefectVanishesOn.extendedProfile3, DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have hRLeJ : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [DefectVanishesOn.extendedProfile3, DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [DefectVanishesOn.extendedProfile3] at hIndexBound
    split_ifs at hIndexBound with h1 h2 h3
    all_goals first
      | exact absurd rfl hIndexBound
      | exact ⟨le_trans hN.hKZeroNonpos h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem sum_rampProfileValue (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (segmentDegree β r + 1), rampProfileValue h β r b (r * b) l μ =
      ∑ l : Fin (segmentDegree β r + 1), ((segmentDegree β r : ℝ) - (l : ℕ) + r) / shiftedLevelCount β r * b := by
  have ha := (peakCenter_pos hh).ne'
  have hρ := (shiftedLevelCount_pos (β := β) hr).ne'
  have hs : ∑ l : Fin (segmentDegree β r + 1), ((segmentDegree β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (segmentDegree β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (segmentDegree β r + 1)
    have hG' : (∑ l : Fin (segmentDegree β r + 1), ((l : ℕ) : ℝ)) * 2 = ((segmentDegree β r : ℝ) + 1) * segmentDegree β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [rampProfileValue]
  generalize max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (segmentDegree β r + 1),
        (T / (3 * scaledHeight2 h * shiftedLevelCount β r) - b / shiftedLevelCount β r) * ((segmentDegree β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end RampProfileBounds

end ZetaTheory.SieveParams
