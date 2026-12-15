/- Reading edition
Bounds the depth ⌈60r/β⌉ from below, shows the ramp profile stays below a cap away from
the peak window, describes peak windows, and computes lifted and excess step families
there.
-/

module

public import P.Zeta.P.PeakWindowRampProfileDefinitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZetaTheory.SieveParams

theorem sixty_mul_div_le_depth (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ segmentDegree β r := by
  unfold segmentDegree
  exact Nat.le_ceil _

theorem six_mul_le_mul_depth {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * segmentDegree β r := by
  have h1 := (div_le_iff₀ hβ).1 (sixty_mul_div_le_depth β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem ramp_numerator_le_off_peak {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scaledHeight2 h * (1 + β) ≤ μ ∨ μ ≤ scaledHeight2 h * (1 - β / 2)) :
    3 * scaledHeight2 h * ((r : ℝ) * b + segmentDegree β r * b / 2) +
        max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * segmentDegree β r * scaledHeight2 h := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hBetaRSpec := six_mul_le_mul_depth hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hLNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scaledHeight2 h
  set r' := (segmentDegree β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have hTNonneg : 0 ≤ T := le_max_left _ _
  have hMulSubLe : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have hDropFactorB : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT hTNonneg
      rw [hT', zero_mul, add_zero]
      have hLinearRBound : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' hRhoNonneg]
      have hScaledBound := mul_le_mul_of_nonneg_left hLinearRBound ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem rampProfileValue_le_offPeakCap {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scaledHeight2 h * (1 + β) ≤ μ ∨ μ ≤ scaledHeight2 h * (1 - β / 2)) :
    rampProfileValue h β r b (r * b) l μ ≤ segmentOffset β r := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hRhoPos : 0 < (shiftedLevelCount β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
    linarith
  have hN := ramp_numerator_le_off_peak (r := r) hh hβ hβ' hb1 l hμ
  unfold rampProfileValue segmentOffset
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * scaledHeight2 h * ((r : ℝ) * b + segmentDegree β r * b / 2) +
        max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2 - l)) * (3 * shiftedLevelCount β r) ≤
      (2 - β / 2) * segmentDegree β r * scaledHeight2 h * (3 * shiftedLevelCount β r) := by nlinarith
  linarith

theorem peak_window_props {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : isPeakWindow h η β k) :
    DefectVanishesOn.overlapsBetaWindow η β k ∧ 0 ≤ k ∧ k < logTwoIndex η := by
  obtain ⟨h1, h2⟩ := hI
  unfold scaledHeight2 at h1 h2
  unfold gridRightEndpoint at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have hExpStepLt : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (logTwoIndex η : ℤ) := by
      unfold logTwoIndex
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem off_peak_dichotomy {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hEtaLe11 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ isPeakWindow h η β k) :
    scaledHeight2 h * (1 + β) ≤ gridRightEndpoint h η k ∨ gridRightEndpoint h η k ≤ scaledHeight2 h * (1 - β / 2) := by
  unfold isPeakWindow at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
    have hExpEtaBound : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : gridRightEndpoint h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold gridRightEndpoint
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ scaledHeight2 h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ scaledHeight2 h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 hExpEtaBound (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem offPeakCap_nonneg (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ segmentOffset β r := by
  unfold segmentOffset
  apply div_nonneg
  · have : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem toNNReal_sub_toNNReal {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem liftedStepFamily_eq_on_window {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (hEtaLe11 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {stepFamily : Φ × Fin (r + 1) → WeightSystem}
    (hle : ∀ α j k, stepFamily α j k ≤ 1) (heq : ∀ α j k, DefectVanishesOn.overlapsBetaWindow η β k → stepFamily α j k = DefectVanishesOn.shiftedRampWeight r α.2 j k)
    (x : GridParameters Φ β r) (j : ℕ) (k : ℤ) :
    liftedStepFamily (β := β) h η stepFamily x j k - (segmentOffset β r).toNNReal = shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [liftedStepFamily, scaledSegmentWeights, rampGridProfile, shiftedUnitFamily, shiftedSegmentWeights]
  split_ifs with hI
  · rw [heq _ _ _ (peak_window_props hh hη hβ' hI).1, toNNReal_sub_toNNReal (offPeakCap_nonneg β hβ' r)]
    simp [DefectVanishesOn.shiftedRampWeight]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((stepFamily x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := rampProfileValue_le_offPeakCap (r := r) hh hβ hβ' hr hb x.2 (off_peak_dichotomy hh hη hEtaLe11 hβ' hI)
    simpa using this

theorem excessWeightFamily_apply {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : GridParameters Φ β r) (j : ℕ) (k : ℤ) :
    excessWeightFamily (β := β) h η k₀ x j k - (segmentOffset β r).toNNReal = shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [excessWeightFamily, extendedSegmentWeights, rampGridProfile, shiftedUnitFamily, shiftedSegmentWeights]
  split_ifs with hI hW hj
  · obtain ⟨-, hKLower, hKUpper⟩ := peak_window_props hh hη hβ' hI
    have hom : DefectVanishesOn.extendedProfile3 r η k₀ x.1.2 j k = DefectVanishesOn.shiftedRampWeight r x.1.2 j k := by
      have hKLtCeil : k < ⌈Real.log 2 / η⌉ := hKUpper
      unfold DefectVanishesOn.extendedProfile3
      simp [hKLower, hKLtCeil]
    rw [hom, toNNReal_sub_toNNReal (offPeakCap_nonneg β hβ' r)]
    simp [DefectVanishesOn.shiftedRampWeight]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold segmentOffset
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end ZetaTheory.SieveParams.towerOutputBound
