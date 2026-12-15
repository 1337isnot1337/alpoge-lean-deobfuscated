/- Reading edition
Derives support and height bounds for transformed grid profiles and proves a uniform lower
bound on selected bins of concentrated profiles.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem support_lt_top_scale_index {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : HasBandSupport η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < topScaleIndex η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have hOnePointThreeThree : (1.33 : ℝ) = 133 / 100 := by norm_num
  have hOnePointFourSeven : (1.47 : ℝ) = 147 / 100 := by norm_num
  have hOnePointEight : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [hOnePointThreeThree] at h1
  rw [hOnePointFourSeven] at h2
  have hKEtaPos : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have hKPos : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast hKPos.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [hOnePointEight]; linarith)
    rwa [Real.log_exp] at this
  unfold topScaleIndex
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem layer_profile_within_bounds {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < topScaleIndex η) (l : ℕ) : (weightedBandProfile r g l).withinBounds m 0 (topScaleIndex η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [weightedBandProfile]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [weightedBandProfile]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [weightedBandProfile]
    rw [if_neg (by have := hg k; omega)]
  · intro j k hNonzero
    simp only [weightedBandProfile] at hNonzero
    split_ifs at hNonzero with h
    · exact hs k (by omega)
    · exact absurd rfl hNonzero

theorem aux_profile_within_bounds {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (auxiliaryBandProfile r η k₀ i).withinBounds r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [auxiliaryBandProfile]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [auxiliaryBandProfile]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [auxiliaryBandProfile]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k hNonzero
    simp only [auxiliaryBandProfile] at hNonzero
    split_ifs at hNonzero <;> first
      | exact absurd rfl hNonzero
      | exact ⟨by omega, by omega⟩

theorem shifted_profiles_bounded_in_band {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : isConcentratedProfile cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : HasBandSupport η m (fun α : Setup3 m r Λ => shiftedHeight2 f α) := by
  refine ⟨fun α k => ?_, fun α k hNonzero => ?_⟩
  · simp only [shiftedHeight2]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [shiftedHeight2] at hNonzero
    have hFNeZero : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ hFNeZero

theorem shifted_profile_ge_half_floor {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (hEtaLe : η ≤ 1 / 10000) (hβ : 0 < β) (hOneLeBeta3 : β ≤ 1 / 500) (hP : isConcentratedProfile cp m η f) :
    ∀ (α : Setup3 m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), overlapsBetaWindow η β k → ⌊cp * m / 2⌋₊ ≤ shiftedHeight2 f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have hOnePointFour : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hExpEtaLe : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have hProductSqBound := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, hOnePointFour]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have hProductSqBound := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, hOnePointFour]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have hTwiceFloorLeF : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hAlphaProperty := α.2
  simp only [shiftedHeight2]
  omega

end ZetaTheory.DefectVanishesOn.BlockApproximation
