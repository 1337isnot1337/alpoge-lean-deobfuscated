/- Reading edition
Expresses a piecewise-linear periodic kernel as a linear combination of scaled quadratic
sawtooth functions across Farey subintervals of [0, 1) and evaluates the integral of the
reciprocal-scaled sawtooth on [0, 1].
-/

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory

noncomputable section

namespace ZetaTheory.QuadraticSawtoothIntegral

def halfFractMulOneSubFract (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

theorem tent_eq_zero_to_fifth {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 0 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_fifth_to_quarter {t : ℝ} (h0 : 1 / 5 ≤ t) (h1 : t < 1 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_quarter_to_third {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_third_to_two_fifths {t : ℝ} (h0 : 1 / 3 ≤ t) (h1 : t < 2 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_two_fifths_to_half {t : ℝ} (h0 : 2 / 5 ≤ t) (h1 : t < 1 / 2) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_half_to_three_fifths {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 3 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_three_fifths_to_two_thirds {t : ℝ} (h0 : 3 / 5 ≤ t) (h1 : t < 2 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_two_thirds_to_three_quarters {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t < 3 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_three_quarters_to_four_fifths {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t < 4 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_four_fifths_to_one {t : ℝ} (h0 : 4 / 5 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hFloorZero : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [halfFractMulOneSubFract, Int.fract, hFloorZero]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 4 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem tent_eq_on_unit_interval {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * t) + halfFractMulOneSubFract t + halfFractMulOneSubFract (5 * t) - 2 * halfFractMulOneSubFract (3 * t) - halfFractMulOneSubFract (4 * t) := by
  rcases lt_or_ge t (1 / 5) with c | c
  · exact tent_eq_zero_to_fifth (by linarith) c
  rcases lt_or_ge t (1 / 4) with c | c
  · exact tent_eq_fifth_to_quarter (by linarith) c
  rcases lt_or_ge t (1 / 3) with c | c
  · exact tent_eq_quarter_to_third (by linarith) c
  rcases lt_or_ge t (2 / 5) with c | c
  · exact tent_eq_third_to_two_fifths (by linarith) c
  rcases lt_or_ge t (1 / 2) with c | c
  · exact tent_eq_two_fifths_to_half (by linarith) c
  rcases lt_or_ge t (3 / 5) with c | c
  · exact tent_eq_half_to_three_fifths (by linarith) c
  rcases lt_or_ge t (2 / 3) with c | c
  · exact tent_eq_three_fifths_to_two_thirds (by linarith) c
  rcases lt_or_ge t (3 / 4) with c | c
  · exact tent_eq_two_thirds_to_three_quarters (by linarith) c
  rcases lt_or_ge t (4 / 5) with c | c
  · exact tent_eq_three_quarters_to_four_fifths (by linarith) c
  exact tent_eq_four_fifths_to_one c h1

theorem tent_eq_sawtooth_comb (y : ℝ) :
    max 0 (1 - 2 * |3 * y - 1 - ⌊2 * y⌋ - ⌊y⌋| - |4 * y - 1 - 2 * ⌊2 * y⌋|) / 2 =
      2 * halfFractMulOneSubFract (2 * y) + halfFractMulOneSubFract y + halfFractMulOneSubFract (5 * y) - 2 * halfFractMulOneSubFract (3 * y) - halfFractMulOneSubFract (4 * y) := by
  have hs : ∀ k : ℤ, halfFractMulOneSubFract ((k : ℝ) * y) = halfFractMulOneSubFract ((k : ℝ) * Int.fract y) := by
    intro k
    unfold halfFractMulOneSubFract
    have e : (k : ℝ) * y = k * Int.fract y + ((k * ⌊y⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [e, Int.fract_add_intCast]
  have h2 : ⌊2 * y⌋ = ⌊2 * Int.fract y⌋ + 2 * ⌊y⌋ := by
    rw [show 2 * y = 2 * Int.fract y + ((2 * ⌊y⌋ : ℤ) : ℝ) by push_cast; unfold Int.fract; ring,
      Int.floor_add_intCast]
  have hy : halfFractMulOneSubFract y = halfFractMulOneSubFract (Int.fract y) := by unfold halfFractMulOneSubFract; rw [Int.fract_fract]
  have s2 := hs 2
  have hSThree := hs 3
  have hSFour := hs 4
  have hSFive := hs 5
  push_cast at s2 hSThree hSFour hSFive
  have hTripleFractEq : 3 * y - 1 - (⌊2 * y⌋ : ℝ) - ⌊y⌋ = 3 * Int.fract y - 1 - ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  have hQuadrupleFractEq : 4 * y - 1 - 2 * (⌊2 * y⌋ : ℝ) = 4 * Int.fract y - 1 - 2 * ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  rw [hTripleFractEq, hQuadrupleFractEq, s2, hSThree, hSFour, hSFive, hy]
  exact tent_eq_on_unit_interval (Int.fract_nonneg y) (Int.fract_lt_one y)

theorem sawtooth_nonneg_and_le_eighth (t : ℝ) : 0 ≤ halfFractMulOneSubFract t ∧ halfFractMulOneSubFract t ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  unfold halfFractMulOneSubFract
  constructor <;> nlinarith [sq_nonneg (2 * Int.fract t - 1)]

theorem measurable_sawtooth : Measurable halfFractMulOneSubFract := by
  unfold halfFractMulOneSubFract
  exact Measurable.div_const (Measurable.mul measurable_fract (measurable_const.sub measurable_fract)) 2

theorem intervalIntegrable_sawtooth_div (χ a b : ℝ) : IntervalIntegrable (fun x => halfFractMulOneSubFract (χ / x)) volume a b := by
  have hm : Measurable (fun x : ℝ => halfFractMulOneSubFract (χ / x)) :=
    measurable_sawtooth.comp (measurable_const.div measurable_id)
  have hb : ∀ x : ℝ, ‖halfFractMulOneSubFract (χ / x)‖ ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := sawtooth_nonneg_and_le_eighth (χ / x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  constructor <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hb)

theorem integral_sawtooth_div_zero_to_chi {χ : ℝ} (hχ : 0 < χ) :
    ∫ x in (0 : ℝ)..χ, halfFractMulOneSubFract (χ / x) = χ * ∫ s in (0 : ℝ)..1, halfFractMulOneSubFract (1 / s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := χ)
    (fun s => halfFractMulOneSubFract (1 / s)) (inv_ne_zero hχ.ne')
  simp only [mul_zero, inv_mul_cancel₀ hχ.ne', inv_inv, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext x
  congr 1
  field_simp

theorem integral_sawtooth_div_chi_to_one {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in χ..1, halfFractMulOneSubFract (χ / x) = (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  have hpos : ∀ x ∈ Set.uIcc χ 1, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le h1] at hx
    exact lt_of_lt_of_le hχ hx.1
  have heq : Set.EqOn (fun x => halfFractMulOneSubFract (χ / x)) (fun x => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2)
      (Set.uIcc χ 1) := by
    intro x hx
    have hx0 := hpos x hx
    rw [Set.uIcc_of_le h1] at hx
    have hle : χ / x ≤ 1 := (div_le_one hx0).mpr hx.1
    simp only [halfFractMulOneSubFract]
    rcases hle.eq_or_lt with he | hlt
    · have hxe : x = χ := by
        field_simp at he
        linarith
      subst hxe
      rw [div_self hχ.ne']
      simp
      field_simp
      ring
    · rw [Int.fract_eq_self.mpr ⟨div_nonneg hχ.le hx0.le, hlt⟩]
      field_simp
      ring
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ Set.uIcc χ 1, HasDerivAt (fun x => (χ * Real.log x + χ ^ 2 * x⁻¹) / 2)
      ((χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) x := fun x hx => by
    have hx0 := (hpos x hx).ne'
    exact (((Real.hasDerivAt_log hx0).const_mul χ).add
      ((hasDerivAt_inv hx0).const_mul (χ ^ 2))).div_const 2
  have hc : ContinuousOn (fun x : ℝ => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) (Set.uIcc χ 1) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.add
    · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne')
    · apply continuousOn_const.mul
      apply ContinuousOn.neg
      exact ((continuous_pow 2).continuousOn).inv₀ fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Real.log_one]
  field_simp
  ring

theorem integral_sawtooth_div_unit {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in (0 : ℝ)..1, halfFractMulOneSubFract (χ / x) =
      χ * (∫ s in (0 : ℝ)..1, halfFractMulOneSubFract (1 / s)) + (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_sawtooth_div χ 0 χ) (intervalIntegrable_sawtooth_div χ χ 1),
    integral_sawtooth_div_zero_to_chi hχ, integral_sawtooth_div_chi_to_one hχ h1]


end ZetaTheory.QuadraticSawtoothIntegral
