/- Reading edition
Proves a linear splitting inequality and band-weight bounds to show that modulus
restriction preserves valuation domination for band block weights with shifted threshold U
- 10 log T.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.N.NormBoundsForRestrictedFamilies
public import P.Zeta.B.BoundedProfileApproximants

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

private theorem linear_third_split_le {n secondIndex scaleParam lambdaNNReal upperLimit c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ scaleParam) (hCSNonneg : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (hScaledLe8 : c * scaleParam ≤ lambdaNNReal) (hLambdaLe6 : lambdaNNReal ≤ upperLimit) (hlo : 3 * n * secondIndex ≤ upperLimit) : (n + 2) * secondIndex + cS * scaleParam ≤ upperLimit := by
  have h1 : 3 * cS * scaleParam ≤ c * scaleParam := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * scaleParam := mul_nonneg hCSNonneg hT
  rcases le_or_gt 0 secondIndex with hY | hY
  · have h3 : (n + 2) * secondIndex ≤ 2 * n * secondIndex := by nlinarith
    nlinarith
  · have h3 : (n + 2) * secondIndex ≤ 0 := by nlinarith
    nlinarith

private theorem bandBlockWeight_withinBounds {η : ℝ} (hη : 0 < η) {m i kl logTwoSteps : ℕ} (hm : 1 ≤ m) (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) :
    (bandBlockWeight η m i).withinBounds m (-(kl : ℤ)) logTwoSteps := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexCondition => ?_⟩
  · intro j j' hjj'
    simp only [bandBlockWeight]
    split_ifs
    · simp only [DefectVanishesOn.shiftedRampWeight]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [bandBlockWeight]
    split_ifs
    · simp only [DefectVanishesOn.shiftedRampWeight]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [bandBlockWeight]
    split_ifs
    · simp only [DefectVanishesOn.shiftedRampWeight]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : DefectVanishesOn.insideCentralWindow η k := by
      by_contra hk
      exact hIndexCondition (by simp [bandBlockWeight, hk])
    obtain ⟨h1, h2⟩ := hb
    have hKNonneg : (0 : ℤ) ≤ k := by
      by_contra hk
      have hKLeNegOne : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) hKNonneg, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have hLogTwoDivEtaLeKTwo : Real.log 2 / η ≤ (logTwoSteps : ℝ) := by rw [hKTwoLower]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (logTwoSteps : ℝ) := by linarith
    exact_mod_cast h7


theorem restrict_dominates_band_weight (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) (restrict2 1 (fun _ : CoordIndex2 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 2) := by
  obtain ⟨baseThreshold, hS⟩ := RescaledBox.ProfileApproximants.band_profile_approx_exist hH
  refine ⟨baseThreshold, fun ce hce => ?_⟩
  obtain ⟨cS, exponentThreshold, hsup⟩ := hS ce hce
  refine ⟨1, max (max exponentThreshold (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hSt W q q₁ _ _ _ hWBound hqW hOneLeQ _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    hUnitNondegenerate hScaledSum4 _ _ hValSub4 _
  have hSupInstance := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl logTwoSteps
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hCSNonneg : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hSt.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowThreeThousandLeT : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc3) hSt.hThetaPowBound
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowThreeThousandLeT
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have hThetaCubeLeS : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowThreeThousandLeT
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hOneLeTheta) hThetaCubeLeS
  have hSLeQuarterT : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ hOneLeTheta (by norm_num))) hThetaCubeLeS
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hSt.scale9.hPowLeH
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)) hSt.hLogHTLeTheta
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hScaledThetaLeCube : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.hKappaLeTheta
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.hmLeTheta2; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have hLogSumLeU : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.hNLeTwoTheta
    linarith
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hQNonneg2 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hQMulTFourthLeN : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) hQNonneg2
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen
    linarith
  have hTPowCLeN : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.epsBound
      linarith
    have hOneLeKappaReal : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.hKeyEq]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeKappaReal hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.alphaSizeBound
  have hCMulLogTLeLogN : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have hNPos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hTPowCLeN
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hTPowCLeN
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.hTwoLeN2
  refine PrimePowerApproximation.dominates_restrict hSt.prime_power_scale_of_bounds hσ hUT (fun _ => hQMulTFourthLeN) (fun _ => hLogSumLeU) y ?_ hValSub4
  intro Q _ hQ hQBounds α
  have hQAtAlpha := hQ α
  obtain ⟨hlo, hhi⟩ := hQBounds α
  have hQPos : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have hLambdaLe6 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hQAtAlpha
  have hLogNLeLogQ : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) hTPowCLeN) hLambdaLe6
  have hThreeCSLeCReal : (3 * cS : ℝ) ≤ c := by exact_mod_cast hCSNonneg
  refine (hSupInstance (bandBlockWeight η m α.2) (bandBlockWeight_withinBounds hSt.hη hSt.m_pos hSt.hKTwoEq)).1 (Q α) ?_ (by linarith)
  exact linear_third_split_le hn2 hLogTNonneg (Nat.cast_nonneg _) hThreeCSLeCReal hCMulLogTLeLogN hLogNLeLogQ hlo

end ZetaTheory.Base.AuxiliaryWitnesses
