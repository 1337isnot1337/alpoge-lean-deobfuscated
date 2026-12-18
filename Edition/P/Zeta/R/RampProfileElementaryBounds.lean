/- Reading edition
Proves elementary bounds for the tent expression in `foldedMin_le` and
`abs_tent_sub_le_mul_sub`, positivity of `scaledHeight2 h` and `gridRightEndpoint`,
positivity of `shiftedLevelCount β r` when `1 ≤ r`, and nonnegativity of
`segmentOffset β r` under `ParameterSet`. For `rampProfileValue`, it proves
monotonicity in the coupled arguments `b` and `r * b`, an upper bound of `1` when
`0 ≤ b` and `b ≤ 1`, nonnegativity under the stated conditions, and vanishing at `0`
when `0 < μ`. It also proves the corresponding `Real.toNNReal` facts and unfolding
equations for `rampGridProfile` and `scaledSegmentWeights`. Note `hWeightNonneg8`,
`hExpEqPow2`, and `hProdLe15` each bind different facts in different proofs. The
theorem names `peakCenter_pos`, `upperEdge_pos`, and `liftedProfile_apply` refer to
`scaledHeight2 h`, `gridRightEndpoint h η k`, and `scaledSegmentWeights`. Those
synonyms are not defined in this file. The names `segment_value_mono2` and
`segment_value_le_one2` are shared with another module, so their suffixes stay.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace RampProfileBounds

theorem foldedMin_le {A b μ : ℝ} (hProdLe15 : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le hProdLe15
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem abs_tent_sub_le_mul_sub {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have hProdLe15 : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem peakCenter_pos (hh : 0 < h) : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity

theorem shiftedLevelCount_pos (hr : 1 ≤ r) : (0 : ℝ) < shiftedLevelCount β r := by
  have : 0 < shiftedLevelCount β r := by unfold shiftedLevelCount; omega
  exact_mod_cast this

theorem upperEdge_pos (hh : 0 < h) (k : ℤ) : 0 < gridRightEndpoint h η k := mul_pos hh (Real.exp_pos _)

theorem segment_offset_nonneg (hN : ParameterSet h η β r k₀) : 0 ≤ segmentOffset β r := by
  have := hN.beta_le_one_twentieth
  unfold segmentOffset
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem segment_value_mono2 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ segmentDegree β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : rampProfileValue h β r b₁ (r * b₁) l μ ≤ rampProfileValue h β r b₂ (r * b₂) l μ := by
  have ha := peakCenter_pos hh
  have hD : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (shiftedLevelCount_pos hr)
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hlNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := abs_tent_sub_le_mul_sub (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold rampProfileValue
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (scaledHeight2 h * b₁) μ - 3 * scaledHeight2 h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (scaledHeight2 h * b₂) μ - 3 * scaledHeight2 h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨hTLower, hTUpper⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * scaledHeight2 h * (b₂ - b₁)) * (((segmentDegree β r : ℝ) / 2 - l) + (segmentDegree β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * scaledHeight2 h * (b₂ - b₁) - (T₂ - T₁)) * ((segmentDegree β r : ℝ) / 2 - ((segmentDegree β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ scaledHeight2 h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem segment_value_le_one2 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (hNonneg6 : 0 ≤ b) (hb1 : b ≤ 1) :
    rampProfileValue h β r b (r * b) l μ ≤ 1 := by
  have ha := peakCenter_pos hh
  have hD : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (shiftedLevelCount_pos hr)
  have hT := foldedMin_le (μ := μ) (mul_nonneg ha.le hNonneg6)
  have hMaxZeroTentNonneg := le_max_left (0 : ℝ) (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ)
  have hCastShiftedLevelCountEqSegmentDegreeAddTwoR : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hSegmentDegreeNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold rampProfileValue
  rw [div_le_one hD, hCastShiftedLevelCountEqSegmentDegreeAddTwoR]
  generalize max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) = T at hT hMaxZeroTentNonneg ⊢
  have e1 : T * ((segmentDegree β r : ℝ) / 2 - l) ≤ T * ((segmentDegree β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hMaxZeroTentNonneg
  have e2 : T * ((segmentDegree β r : ℝ) / 2) ≤ scaledHeight2 h * b * ((segmentDegree β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have hExpEqPow2 : 0 ≤ scaledHeight2 h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have hWeightNonneg8 : 0 ≤ scaledHeight2 h * segmentDegree β r * (1 - b) := mul_nonneg (mul_nonneg ha.le hSegmentDegreeNonneg) (by linarith)
  have hMulRNonneg : 0 ≤ scaledHeight2 h * r := mul_nonneg ha.le hr0
  have hScaledHeightMulSegmentDegreeNonneg : 0 ≤ scaledHeight2 h * segmentDegree β r := mul_nonneg ha.le hSegmentDegreeNonneg
  linarith

theorem rampProfileValue_nonneg (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ segmentDegree β r) (μ : ℝ) {b : ℝ} (hNonneg6 : 0 ≤ b) :
    0 ≤ rampProfileValue h β r b (r * b) l μ := by
  have ha := peakCenter_pos hh
  have hD : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (shiftedLevelCount_pos hr)
  have hT := foldedMin_le (μ := μ) (mul_nonneg ha.le hNonneg6)
  have hMaxZeroTentNonneg := le_max_left (0 : ℝ) (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hSegmentDegreeNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold rampProfileValue
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) = T at hT hMaxZeroTentNonneg ⊢
  have e1 : 0 ≤ T * ((segmentDegree β r : ℝ) - l) := mul_nonneg hMaxZeroTentNonneg (by linarith)
  have e2 : T * ((segmentDegree β r : ℝ) / 2) ≤ scaledHeight2 h * b * ((segmentDegree β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have hExpEqPow2 : 0 ≤ scaledHeight2 h * r * b := mul_nonneg (mul_nonneg ha.le hr0) hNonneg6
  have hWeightNonneg8 : 0 ≤ scaledHeight2 h * segmentDegree β r * b := mul_nonneg (mul_nonneg ha.le hSegmentDegreeNonneg) hNonneg6
  linarith

theorem rampProfileValue_zero (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : rampProfileValue h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (scaledHeight2 h * 0) μ - 3 * scaledHeight2 h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold rampProfileValue
  rw [hm]
  simp

theorem rampGridProfile_apply (ω : WeightSystem) (l j : ℕ) (k : ℤ) :
    rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (rampProfileValue h β r (ω j k) (r * ω j k) l (gridRightEndpoint h η k)) := by
  simp only [rampGridProfile, NNReal.coe_mul, NNReal.coe_natCast]

theorem liftedProfile_apply (ω : WeightSystem) (l j : ℕ) (k : ℤ) :
    scaledSegmentWeights h η β r ω l j k = Real.toNNReal (rampProfileValue h β r (ω j k) (r * ω j k) l (gridRightEndpoint h η k)) :=
  rampGridProfile_apply ω l j k

theorem toNNReal_ramp_mono (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ segmentDegree β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (rampProfileValue h β r x (r * x) l μ) ≤ Real.toNNReal (rampProfileValue h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (segment_value_mono2 hh hr hl μ (by exact_mod_cast hxy))

theorem toNNReal_ramp_le_one (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (rampProfileValue h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (segment_value_le_one2 hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem toNNReal_ramp_zero (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (rampProfileValue h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (gridRightEndpoint h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, rampProfileValue_zero l (upperEdge_pos hh k), Real.toNNReal_zero]

end RampProfileBounds

end ZetaTheory.SieveParams
