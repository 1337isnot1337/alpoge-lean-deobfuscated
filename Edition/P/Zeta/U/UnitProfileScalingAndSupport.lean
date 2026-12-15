/- Reading edition
Shows that unit profiles are invariant under positive rescaling, decrease with the row
index, vanish beyond r, and lie in an explicit exponential window.
-/

module
public import P.Zeta.S.SmallIndexThresholdCounts

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates ZetaTheory.MatrixExpBound ZetaTheory.SieveParams

theorem grid_endpoint_eq_mul_unit (h η : ℝ) (k : ℤ) : gridRightEndpoint h η k = h * gridRightEndpoint 1 η k := by
  simp [gridRightEndpoint]

theorem profile_kernel_scale_cancel {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    rampProfileValue h β r b c l (h * t) = rampProfileValue 1 β r b c l t := by
  unfold rampProfileValue scaledHeight2
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((shiftedLevelCount β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem in_band_iff_unit_scale {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : isPeakWindow h η β k ↔ isPeakWindow 1 η β k := by
  unfold isPeakWindow scaledHeight2 gridRightEndpoint
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem unitMonomialSupport_scale_invariant {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : shiftedSegmentWeights h η β r l = shiftedSegmentWeights 1 η β r l := by
  funext ν k
  unfold shiftedSegmentWeights
  rw [grid_endpoint_eq_mul_unit h η k, profile_kernel_scale_cancel hh]
  by_cases hk : isPeakWindow 1 η β k
  · simp only [(in_band_iff_unit_scale hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬isPeakWindow h η β k := fun h' => hk ((in_band_iff_unit_scale hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem profile_kernel_mono_amplitude {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    rampProfileValue h β r b₁ (r * b₁) l μ ≤ rampProfileValue h β r b₂ (r * b₂) l μ := by
  unfold rampProfileValue
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  set a := scaledHeight2 h
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hlNonneg2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(segmentDegree β r : ℝ) / 2 - l| ≤ (segmentDegree β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have hMinIncrementLe : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((segmentDegree β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem oddTheta_nonneg {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ segmentOffset β r := by
  unfold segmentOffset
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem profile_kernel_le_one {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : rampProfileValue h β r b (r * b) l μ ≤ 1 := by
  unfold rampProfileValue
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  set a := scaledHeight2 h
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hlNonneg2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have hMaxNonneg : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2 - l) ≤
      a * ((segmentDegree β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) hMaxNonneg).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (segmentDegree β r : ℝ) * b ≤ a * segmentDegree β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le hRhoNonneg, mul_nonneg ha.le hr0]

theorem unitMonomialSupport_le_one {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r)
    (ν : ℕ) (k : ℤ) : shiftedSegmentWeights h η β r l ν k ≤ 1 := by
  unfold shiftedSegmentWeights
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := profile_kernel_le_one hh β r hl hb1 (gridRightEndpoint h η k)
    linarith [oddTheta_nonneg hβ r]
  · exact zero_le_one

theorem unitMonomialSupport_antitone {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) (k : ℤ) :
    Antitone fun ν => shiftedSegmentWeights h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [shiftedSegmentWeights]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply profile_kernel_mono_amplitude hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem unitMonomialSupport_zero_of_row_ge {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : shiftedSegmentWeights h η β r l ν k = 0 := by
  unfold shiftedSegmentWeights
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := oddTheta_nonneg hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : shiftedLevelCount β 0 = 0 := by simp [shiftedLevelCount, segmentDegree]
      simp [rampProfileValue, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < gridRightEndpoint h η k := by unfold gridRightEndpoint; exact mul_pos hh (Real.exp_pos _)
      have hz : rampProfileValue h β r 0 (r * 0) l (gridRightEndpoint h η k) = 0 := by
        unfold rampProfileValue
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem in_band_of_unit_profile_ne_zero {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : shiftedSegmentWeights h η β r l ν k ≠ 0) : isPeakWindow h η β k := by
  by_contra hk
  exact hP (by simp only [shiftedSegmentWeights, hk, ↓reduceIte])

theorem unit_band_exp_bounds {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : isPeakWindow 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [scaledHeight2, gridRightEndpoint] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem index_nonneg_of_one_lt_exp {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem lt_log_two_index_of_exp_lt_two {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < logTwoIndex η := by
  unfold logTwoIndex
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end ZetaTheory.SieveParams.towerOutputBound
