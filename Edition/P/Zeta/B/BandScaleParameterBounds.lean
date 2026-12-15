/- Reading edition
From band-scale hypotheses with M = G·κ·(r+1) and κ = ⌈ε1⁻²⌉, derives that max(Θ,
constant) dominates r, κ, ε1⁻¹ and log Y, with power bounds against T and an admissible
integer radius.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

theorem le_rpow_inv_of_pow_le3 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem band_scale_parameter_bounds (AuxResidueFamily windowProfileFamily2 : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : InfiniteDepthScaling) (h η ε₁ : ℝ) (r κ hSymm9 M : ℕ),
    BandScaleBounds c Θ sc h η M → M = hSymm9 * κ * (r + 1) → 1 ≤ r → 1 ≤ hSymm9 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ AuxResidueFamily ∧ (κ : ℝ) ≤ max Θ AuxResidueFamily ∧ ε₁⁻¹ ≤ max Θ AuxResidueFamily ∧ Real.log sc.Y ≤ max Θ AuxResidueFamily ∧ 100 ≤ max Θ AuxResidueFamily ∧
      (AuxResidueFamily : ℝ) ≤ max Θ AuxResidueFamily ∧ max Θ AuxResidueFamily ^ windowProfileFamily2 ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ AuxResidueFamily ^ AuxResidueFamily ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (hSymm9 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(AuxResidueFamily + 1) * (windowProfileFamily2 + AuxResidueFamily + 1) + 3001, fun c hc Θ sc h η ε₁ r κ hSymm9 M hS hM hr hUpperBound2 hε0 hEpsUpperBound hInvEpsLe hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowCLeT : Θ ^ c ≤ sc.T := hS.pow_le
  have hThetaPowLeT : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ hOneLeTheta hn).trans hThetaPowCLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := (one_le_pow₀ hOneLeTheta).trans hThetaPowCLeT
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 (by omega)
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hTLeH : sc.T ≤ h := hTLeTPow.trans hh
  have hHNonneg : 0 ≤ h := by linarith
  have hTenLeInvEps : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 hEpsUpperBound
    simpa using this
  have hOneLeKappa : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have hGKappaPos : 0 < hSymm9 * κ := Nat.mul_pos (by omega) (by omega)
  have hKappaLeM : κ ≤ M := by
    rw [hM]
    calc κ ≤ hSymm9 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ hSymm9 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) hGKappaPos
  have hGLeM : hSymm9 ≤ M := by
    rw [hM]
    calc hSymm9 ≤ hSymm9 * κ := Nat.le_mul_of_pos_right hSymm9 (by omega)
      _ ≤ hSymm9 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hMLeTheta : (M : ℝ) ≤ Θ := hS.names
  have hRLeTheta : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) hMLeTheta
  have hKappaLeTheta : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast hKappaLeM) hMLeTheta
  have hGLeTheta : (hSymm9 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hGLeM) hMLeTheta
  have hThetaLeMax : Θ ≤ max Θ (AuxResidueFamily : ℝ) := le_max_left _ _
  have hCastLeMax : (AuxResidueFamily : ℝ) ≤ max Θ (AuxResidueFamily : ℝ) := le_max_right _ _
  have hMaxNonneg : 0 ≤ max Θ (AuxResidueFamily : ℝ) := by linarith
  have hCastLeThetaPow : (AuxResidueFamily : ℝ) ≤ Θ ^ (AuxResidueFamily + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (AuxResidueFamily + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (AuxResidueFamily : ℝ) := Nat.cast_nonneg AuxResidueFamily
    nlinarith
  have hThetaLeThetaPow : Θ ≤ Θ ^ (AuxResidueFamily + 1) := by simpa using pow_le_pow_right₀ hOneLeTheta (show 1 ≤ AuxResidueFamily + 1 by omega)
  have hMaxLeThetaPow : max Θ (AuxResidueFamily : ℝ) ≤ Θ ^ (AuxResidueFamily + 1) := max_le hThetaLeThetaPow hCastLeThetaPow
  have hMaxPowLeT : ∀ n : ℕ, n ≤ windowProfileFamily2 + AuxResidueFamily + 1 → max Θ (AuxResidueFamily : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (AuxResidueFamily : ℝ) ^ n ≤ (Θ ^ (AuxResidueFamily + 1)) ^ n := pow_le_pow_left₀ hMaxNonneg hMaxLeThetaPow n
      _ = Θ ^ ((AuxResidueFamily + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := hThetaPowLeT _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have hLogYLeMax : Real.log sc.Y ≤ max Θ (AuxResidueFamily : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.hNBound5
      have := hS.hSymm
      nlinarith
  have hTwiceMaxPowLeT : 2 * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily ≤ sc.T := by
    calc 2 * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily ≤ max Θ (AuxResidueFamily : ℝ) * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily := by gcongr; linarith
      _ = max Θ (AuxResidueFamily : ℝ) ^ (AuxResidueFamily + 1) := by ring
      _ ≤ sc.T := hMaxPowLeT _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily := by
      have := pow_nonneg hMaxNonneg AuxResidueFamily
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (AuxResidueFamily : ℝ) ^ AuxResidueFamily ≤ sc.T / 2 by linarith) hHNonneg
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) hHNonneg
    nlinarith
  have hThetaSqPowHundredLeT : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact hThetaPowLeT _ (by omega)
  have hThetaCubePowThousandLeT : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact hThetaPowLeT _ (by omega)
  have hThetaSqEstimate := le_rpow_inv_of_pow_le3 (by positivity) (by norm_num) hThetaSqPowHundredLeT
  have hThetaCubeEstimate := le_rpow_inv_of_pow_le3 (by positivity) (by norm_num) hThetaCubePowThousandLeT
  push_cast at hThetaSqEstimate hThetaCubeEstimate
  refine ⟨hRLeTheta.trans hThetaLeMax, hKappaLeTheta.trans hThetaLeMax, hInvEpsLe.trans hThetaLeMax, hLogYLeMax, hΘ.trans hThetaLeMax, hCastLeMax, hMaxPowLeT windowProfileFamily2 (by omega), hR,
    hRLeTheta.trans hThetaLeT, hGLeTheta.trans hThetaLeT, hOneLeKappa, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have hTwiceThetaLeThetaMulSelf : 2 * Θ ≤ Θ * Θ := by nlinarith
    have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul hMLeTheta hTwiceThetaLeThetaMulSelf (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := hThetaCubeEstimate

end ZetaTheory.DefectVanishesOn.BandUpperComparison
