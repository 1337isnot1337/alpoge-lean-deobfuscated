/- Reading edition
Proves elementary power comparisons such as T^(−1/3) ≤ Θ^(−a), then assembles a lifted
normalized band family estimate whose entropy and error carry explicit constants times δ,
r²o and Θ^(−A).
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.G.GradedProfileComparisonBound
public import P.Zeta.G.GradedProfileVanishingWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.LiftedFamilyEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem le_rpow_one_div_thousand_of_pow_le {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (hPowerBound15 : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) hPowerBound15 (by norm_num)

theorem rpow_neg_third_le_theta_pow {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hPowerBound15 : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) hPowerBound15 (by norm_num)
  have hTPos4 : 0 ≤ T := le_trans (pow_nonneg h0 c) hPowerBound15
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hTPos4 _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem lifted_band_family_entropy_bound (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      PrimePowerApproximation.UniformStackApproximation sc (fun α : σ₀ × Fin (r + 1) => (weightedBandProfile r (g α.1) α.2).toBoundedStep h η)
        (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨thresholdConst, hU⟩ := GradedProfileComparison.graded_profile_comparison_bound hH hT
  refine ⟨max thresholdConst 20, fun ce hce => ?_⟩
  obtain ⟨uniformConst, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨energyConst, hE⟩ := GradedProfileComparison.exists_graded_profile_weights hH ce
  refine ⟨max uniformConst 0, fun C hC A => ?_⟩
  obtain ⟨uniformBoundConst, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max uniformBoundConst energyConst) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hProdCompat hEnergy h1r hrm hmn hSize hEta hEtaLe hqScale hlq hq' hRadiusEstimate hRadiusUpper
    hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hDeltaLower3 hUnitNondegenerate hScaledSum4 S
  have hCNonneg : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : uniformBoundConst ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hConstLeC : energyConst ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hCeilLeC : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have hcLarge2 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) hCeilLeC
  have hLinearAbsLeC : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast hCeilLeC
    push_cast at h2
    linarith
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have hHundredLeTheta : 100 ≤ Θ := hEnergy.ge
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hPowerBound15 : Θ ^ c ≤ sc.T := hEnergy.pow_le
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by omega)) hPowerBound15
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPos4 : 0 < sc.T := by linarith
  have hThetaLeTPow : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_rpow_one_div_thousand_of_pow_le hOneLeTheta (by omega) hPowerBound15
  have hTi : PrimePowerApproximation.isAdmissible2 sc := by
    refine ⟨?_, le_trans hEnergy.hSymm hThetaLeTPow, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta _
        _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta hcLarge2
        _ ≤ sc.T := hPowerBound15
    · rw [hProdCompat.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos4.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT hTwentyLeCe)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans hEnergy.names hThetaLeTPow
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq hQSpec J
  have hqPrimeBound : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := hNonzero
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have hTPowLeK : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg hTPos4.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ hOneLeT) hTPowLeK
  set Q₀ : ℕ := Finset.univ.sup Q * K with hQZeroSize2
  have hQAlphaPos : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have hQZeroEq2 : (Q₀ : ℝ) = Q α₀ * K := by rw [hQZeroSize2, hα₀]; push_cast; ring
  have hQAlphaLeQZero : (Q α₀ : ℝ) ≤ Q₀ := by rw [hQZeroEq2]; nlinarith
  have hQZeroPos : (0 : ℝ) < Q₀ := lt_of_lt_of_le hQAlphaPos hQAlphaLeQZero
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at hQZeroPos
    simp at hQZeroPos⟩
  have hQMulLeQZero : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [hQZeroEq2]
    exact mul_le_mul h2 hTPowLeK (pow_nonneg hTPos4.le 4) hQAlphaPos.le
  have hLogQZeroBound2 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [hQZeroEq2, Real.log_mul hQAlphaPos.ne' (by linarith)]
    have h1 := (hQSpec α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hLogQZeroBound : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg hCNonneg (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast hcLarge2
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 hLogTNonneg
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
    linarith
  have hqPrimeLeQZero : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (hqPrimeBound α₀) hQAlphaLeQZero
  have hLogYLeLogQZero : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (hQSpec α₀).1 (Real.log_le_log hQAlphaPos hQAlphaLeQZero)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hqPrimeNonneg : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQZeroLower3 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right hqPrimeNonneg hOneLeTPowTen) hqPrimeLeQZero)
  obtain ⟨J₀⟩ := hE c hConstLeC Θ B x w sc h η m r σ₀ g hProdCompat hEnergy h1r hrm hmn hSize hEta hEtaLe hTi Q₀ hQZeroLower3 hLogQZeroBound
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy h1r hrm hmn hSize hEta hEtaLe hqScale hlq hq'
    hRadiusEstimate hRadiusUpper hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hDeltaLower3 hUnitNondegenerate hScaledSum4 hTi S Q₀ hqPrimeLeQZero hLogYLeLogQZero hLogQZeroBound2 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 hqPrimeNonneg) (hqPrimeBound α)
  have hd := PrimePowerApproximation.transfer_le (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (fun _ => hLogQZeroBound) J₀ h₀ hq4 (fun α => hQMulLeQZero α) J
  refine TransferCertificate.le_mono_error2 hd ?_
  have he : PrimePowerApproximation.lowDigitSum sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [PrimePowerApproximation.lowDigitSum]
    rw [this]
    exact rpow_neg_third_le_theta_pow hOneLeTheta hPowerBound15 (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hHundredLeTheta) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end ZetaTheory.DefectVanishesOn.LiftedFamilyEntropy
