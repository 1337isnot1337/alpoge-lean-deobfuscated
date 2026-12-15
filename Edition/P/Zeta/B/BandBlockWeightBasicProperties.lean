/- Reading edition
Establishes pointwise properties of the band-restricted block weight, including inner-band
inclusion, a finite-difference lower bound in the j index, comparison with the extended
weight, and indicator simplification.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.DefectVanishesOn

theorem band_mem_of_inner_band {η β : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hβ : β ≤ 1 / 20) {k : ℤ} (hk : overlapsBetaWindow η β k) :
    insideCentralWindow η k := by
  obtain ⟨h1, h2⟩ := hk
  have hm : 49 / 50 ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hp : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add]
    simp
  have e1 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB := Real.exp_pos η
  have hC := Real.exp_pos (k * η)
  refine ⟨?_, ?_⟩
  · have hA' : 133 / 100 ≤ Real.exp ((k + 1) * η) := by linarith
    have := mul_le_mul hA' hm (by norm_num) (Real.exp_pos _).le
    rw [e1]
    linarith
  · have hE : Real.exp η ≤ 50 / 49 := by nlinarith
    have hC' : Real.exp (k * η) ≤ 147 / 100 := by linarith
    have := mul_le_mul hC' hE hB.le (by norm_num)
    rw [e2]
    linarith

theorem bandBlockWeight_le_mul_diff {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) (k : ℤ) :
    (bandBlockWeight η m i j k : ℝ) ≤ m * ((bandBlockWeight η m i j k : ℝ) - bandBlockWeight η m i (j + 1) k) := by
  unfold bandBlockWeight DefectVanishesOn.shiftedRampWeight
  split_ifs with hk
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have e1 : ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) / m = ((i : ℝ) + j) / m + 1 / m := by
      push_cast
      ring
    rw [e1]
    set t := ((i : ℝ) + j) / m with ht
    have hTNonneg : 0 ≤ t := div_nonneg (by positivity) hm0.le
    have hu : (m : ℝ) * (1 / m) = 1 := by field_simp
    have hu0 : 0 < 1 / (m : ℝ) := by positivity
    rcases le_total (1 - t) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]
      simp
    · rcases le_total (1 - (t + 1 / m)) 0 with h2 | h2
      · rw [max_eq_left h1, max_eq_right h2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') h1]
      · rw [max_eq_left h1, max_eq_left h2,
          show 1 - t - (1 - (t + 1 / (m : ℝ))) = 1 / m by ring, hu]
        linarith
  · simp

theorem bandBlockWeight_le_extended {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (m i j : ℕ) (k : ℤ) :
    bandBlockWeight η m i j k ≤ extendedProfile3 m η k₀ i j k := by
  unfold bandBlockWeight
  split_ifs with hk
  · obtain ⟨h1, h2⟩ := hk
    have hKNonneg : 0 ≤ k := by
      have hpos : 0 < (k : ℝ) * η := by
        rw [← Real.exp_lt_exp, Real.exp_zero]
        linarith
      have : (0 : ℝ) ≤ k := by
        by_contra hc
        push_neg at hc
        nlinarith
      exact_mod_cast this
    have hlt : k < ⌈Real.log 2 / η⌉ := by
      have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
      have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
      have h5 := Int.le_ceil (Real.log 2 / η)
      have hKSuccLtCeil : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by
        push_cast
        linarith
      have h7 : k + 1 < ⌈Real.log 2 / η⌉ := by exact_mod_cast hKSuccLtCeil
      omega
    unfold DefectVanishesOn.extendedProfile3
    rw [if_pos ⟨hKNonneg, hlt⟩]
  · exact zero_le

theorem bandBlockWeight_eq_zero_of_not_mem {η : ℝ} {k : ℤ} (hk : ¬ insideCentralWindow η k) (m i j : ℕ) : bandBlockWeight η m i j k = 0 := by
  simp [bandBlockWeight, hk]

theorem bandBlockWeight_eq_blockVector {η : ℝ} {k : ℤ} (hk : insideCentralWindow η k) (m i j : ℕ) : bandBlockWeight η m i j k = shiftedRampWeight m i j k := by
  simp [bandBlockWeight, hk]

end ZetaTheory.Base
