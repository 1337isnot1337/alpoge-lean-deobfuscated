/- Reading edition
Uses the band approximant hypothesis and support bounds to obtain simultaneous vanishing
weights for graded profiles at sufficiently large admissible moduli.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.B.BoundedStepLogarithmicBands

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GradedProfileComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem layer_profile_within_bounds {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (hAdmissible35 : HasBandSupport η m g) (a : σ₀) (l : ℕ) :
    (weightedBandProfile r (g a) l).withinBounds m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [weightedBandProfile]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [weightedBandProfile]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := hAdmissible35.1 a k; omega
    simp [weightedBandProfile, this]
  · intro j k hIndexLe
    have hj : j < g a k := by
      by_contra hj
      exact hIndexLe (by simp [weightedBandProfile, hj])
    obtain ⟨h1, h2⟩ := hAdmissible35.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have hKSuccLe : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem exists_graded_profile_weights (hH : BandApproximantExists) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.VanishingWeights sc Q₀ ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g hProdCompat hEnergy h1r hrm hmn hAdmissible35 hEta hEtaLe _ Q₀ _ hQ hLogQZero
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hProdCompat.hPowLeH
  have hHPos : 0 < h := by linarith
  have hOneLeHT : 1 ≤ h * sc.T := by nlinarith
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := by linarith
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [hEnergy.ge]) (by omega)) hEnergy.pow_le
  have hHTPowLe : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hcF
  have hOneLeY : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num)
    have h1 := (sc.bounded2 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ hOneLeHT) hProdCompat.lamLower
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set grid := WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hHPos hEta hEtaLeOneFiftieth 0 k₁ with hgr
  have hβ : grid.β = h := by simp [grid, WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
  have hLogLeHalf : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) hEta.le
  have hKOneNonneg : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (grid.K : ℝ) = k₁ := by
    simp only [grid, WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg hKOneNonneg
  have hK1Lt : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have hGridEtaEq : grid.η = η := by simp [grid, WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
  have hWideScale : GridParameters cF sc grid sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hProdCompat.lowerBound4, ?_, hProdCompat.tauLe⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hLogLeHalf (inv_nonneg.2 hEta.le)
      have h2 := hEnergy.eta
      have h3 := hEnergy.ge
      nlinarith
    · rw [hK, hGridEtaEq]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right hK1Lt hEta
        rw [add_mul, div_mul_cancel₀ _ hEta.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ hOneLeT hcF) hProdCompat.hPowLeH
    · rw [hβ]; exact le_trans hHTPowLe hProdCompat.lamLower
    · rw [hβ]; exact le_trans hHTPowLe hProdCompat.lambdaLe
    · intro P hP
      obtain ⟨h1, h2⟩ := hProdCompat.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hOneLeT hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (grid.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans hHTPowLe hProdCompat.scaleCondition
  have hτ : grid.β⁻¹ ≤ sc.τ := by rw [hβ]; exact hProdCompat.hLowScale
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have hProductLeQZero : sc.Y ^ sc.n * (grid.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ hOneLeY (by omega)) hHTPowLe (by positivity)
      (by positivity)) hQ
  have hLogQZeroLeT : Real.log Q₀ ≤ sc.T := by
    refine le_trans hLogQZero ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, hIntervalBound, -⟩ := WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties (weightedBandProfile r (g α.1) α.2)
    (layer_profile_within_bounds hEta h1r hAdmissible35 α.1 α.2) hHPos hEta hEtaLeOneFiftieth
  have hIntervalProperty : IsDecreasingProfile sc.n ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc grid hWideScale hG hProdCompat.eEq hτ _ Q₀ hIntervalProperty hIntervalBound hle hProductLeQZero hLogQZeroLeT

end ZetaTheory.DefectVanishesOn.GradedProfileComparison
