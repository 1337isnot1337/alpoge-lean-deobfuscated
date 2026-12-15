/- Reading edition
Combines band approximant existence with the main frame approximation hypothesis to obtain
an upper comparison with a half-weighted partition and a half-weighted stack.
-/

module

public import P.Zeta.A.AuxiliaryBandTieredWeight
public import P.Zeta.G.GoodGridPointExistence
public import P.Zeta.B.BandScaleParameterBounds
public import P.Zeta.I.IntermediateModulusExistence
public import P.Zeta.L.LowDigitErrorTermComparison
public import P.Zeta.G.GroupedResidueLift
public import P.Zeta.S.ScaledConstantPlusFamily
public import P.Zeta.W.WeightedStackComparisonBounds
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

namespace BandUpperComparison

theorem exists_approximants_of_profiles_eq {w : Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, CellStableFamily w sc q (F α)) (hζ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) :
    ∃ ζ' : ∀ α, CellStableFamily w sc q (F' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ' α)) ∧
      (fun α => (ζ' α).toStructuralData) = fun α => (ζ α).toStructuralData := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end BandUpperComparison


theorem main_approximation_assembly (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (modulus5 : ℕ)
      (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ modulus5 → (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : BandExpansionData w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), CellStableFamily w sc q₁ ((auxiliaryBandProfile r η ⌊Real.log ε₁ / η⌋ α.2).toBoundedStep h η),
      (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) →
      Le liftAdd (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5)
        (TransferCertificate.add (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ₁ α).toStructuralData)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, hC1Bound⟩ := BandUpperComparison.exists_uniform_graded_flag_bound
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have hC0Le : c₀ ≤ ce := le_of_max_le_left hce
  have hTwentyLe : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨baseConst, thetaBound, hCard, hLocal⟩ := hTS ce hC0Le
  obtain ⟨cG, hCG⟩ := BandUpperComparison.exists_good_grid_point c₀ hCard
  obtain ⟨cAux2, hCAux⟩ := BandUpperComparison.band_scale_parameter_bounds thetaBound hCard
  obtain ⟨scaleFactor, hScaleFactor, cN, hN⟩ := BandUpperComparison.exists_intermediate_modulus thetaBound hCard
  obtain ⟨errorScale, cIndex, hE⟩ := BandUpperComparison.exists_scaled_error_bound baseConst thetaBound C₁
  obtain ⟨C, hOneLeC, hC1LeC, hScaleLeC, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ scaleFactor ≤ C ∧ errorScale ≤ C :=
    ⟨max (max (max C₁ scaleFactor) errorScale) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨cI, hI⟩ := hC1Bound C hC1LeC ce
  obtain ⟨c, hCGLe, hCAuxLe, hCNLe, hCIndexLe, hCILe⟩ : ∃ c : ℕ, cG ≤ c ∧ cAux2 ≤ c ∧ cN ≤ c ∧ cIndex ≤ c ∧ cI ≤ c :=
    ⟨cG + cAux2 + cN + cIndex + cI, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, hOneLeC, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ modulus5 D R o ε U δ hS hSt hr1 hrm hmn hSize hEta hEtaLe hGNe hε0
    hkAux4 hInvEpsLe hκ hqScaledLe hLogQLe12 hQOneBound2 hQPrimeBound4 hRadiusAux2 hEncodedGe hEncodedLe2 hD0 hD1 hR1 hONonneg hOBound4 hDeltaLower3 hU S ζ₁ hζ₁
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hHPos : 0 < h := lt_of_lt_of_le (pow_pos hTPos c) hS.hPowLeH
  have hCardIndex : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hCardPos : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨hScaleOk, graphSubgroup, hGerm, hKAux, hSlash, hBalance, hValid, hGLePow, hGPowLeLambda⟩ :=
    hCG c hCGLe ce hC0Le hTwentyLe B x Θ sc h η ε₁ _ hS hSt hε0 hkAux4 hInvEpsLe
  obtain ⟨hrAux, hKappaLe2, hEpsInvLeAux, hScaleBound, hHundredLe, hThetaLowerAux, hThetaLeT, ⟨R₀, hRLower, hR0Bound⟩, hrScale, hG, hKappaLeAux, hΛ, hThetaBound⟩ :=
    hCAux c hCAuxLe Θ sc h η ε₁ r κ (Fintype.card G) _ hSt hCardIndex hr1 hCardPos hε0 hkAux4 hInvEpsLe hκ hS.hPowLeH
  have hOneLeQ : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, hCeilLe, hN2, hNCubeLe, hNFourth, hPowerBound⟩ :=
    hN C hScaleLeC c hCNLe sc.T ε₁ κ r q₁ q' hHundredLeT hε0 hkAux4 hr1 hKappaLeAux hOneLeQ hQOneBound2 hQPrimeBound4
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have hQPrimeLe : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have hMulLe := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul hMulLe h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqScaledLe
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have hLogNLe : Real.log N ≤ max Θ thetaBound := by
    have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log hNPos (hCeilLe.trans hQPrimeLe)).trans (hLogQLe12.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with hkLeLam
  set stepCount : ℕ := ⌈Real.log 2 / η⌉₊ with hKTwoLower
  have hScaleReal : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, hEProp, hEBound⟩ := hLocal w sc graphSubgroup hBalance hValid hGLePow hGPowLeLambda hS.eEq hScaleOk ε₁ (max Θ thetaBound) r κ hε0 hkAux4
    (by rw [hGerm]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) hrAux hKappaLe2 hEpsInvLeAux (hSt.hSymm.trans (le_max_left _ _)) hHundredLe hThetaLowerAux hThetaLeT
    (Real.toNNReal (2 / 5 * h)) kl kl stepCount le_rfl (by rw [hKAux]) (by rw [hScaleReal, hGerm, hSlash]) (by rw [hGerm])
    (by rw [hGerm]) N hN2 hLogNLe
  obtain ⟨-, -, -, hEstimate⟩ := hEBound R₀ (by rw [hScaleReal]; exact hRLower) (by rw [hScaleReal]; exact hR0Bound)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (auxiliaryBandProfile r η ⌊Real.log ε₁ / η⌋ α.2).toBoundedStep h η) =
      fun α => BlockIndex3.tieredWeight graphSubgroup kl kl stepCount (α.1.2, α.2) :=
    funext fun α => BandUpperComparison.auxiliaryBandProfile_eq_tieredWeight graphSubgroup h η ε₁ r κ hr1 hGerm hε0 hkAux4 hSlash α.1.2 α.2
  obtain ⟨ζ, hZeta5, hZetaSpec⟩ := BandUpperComparison.exists_approximants_of_profiles_eq hF ζ₁ hζ₁
  have hOneLeSqrtCard : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have hWeightNonneg : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLogProdLe4 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ hThetaBound
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hShiftedAll : ∀ v : ProjectiveLineShells.IntegralProjectivePoint, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (Filter.nodeWeight v)
      (GradedFlag.pushNodeFamily (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y)))
      ((modulus5 : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [hScaleReal]
    exact hI c hCILe Θ B x w sc h η m r (G × Fin κ) g q q' modulus5 D R o ε U δ hS hSt hr1 hrm hmn hSize hqScaledLe hLogQLe12 hEncodedGe
      hEncodedLe2 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ hONonneg hOBound4 hDeltaLower3 hU S v
  have hle : ∀ v : ProjectiveLineShells.IntegralProjectivePoint, Le (BlockIndex3.liftResidues (G := G) 𝓔 N)
      (GradedFlag.pushNodeFamily (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
      (StructuralData.stack fun _ : G => TransferCertificate.reweight ((0 : ℕ) : ℝ≥0) id (Filter.filterFamily (w := w) r v (Filter.gridLiftInt 𝓔 N)))
      (PrimePowerApproximation.lowDigitSum sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    TransferCertificate.le_mono_error2 (by
      have hl := BlockIndex3.GroupedResidueLift.liftResidues_le hScaleOk v 𝓔 N _ Θ hinj hEProp hNCubeLe hQPrimeLe hLogQLe12 hSt.ge 0
        (by simpa using hThetaNonneg) (by simpa using hrScale) hThetaBound (descendingWeightedStack r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right hWeightNonneg hOneLeSqrtCard)
  have hx := hEstimate G (fun _ => q') (fun v => GradedFlag.pushNodeFamily (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (descendingWeightedStack r S.st.y)) (fun _ => 0) (PrimePowerApproximation.lowDigitSum sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    hG hLogProdLe4 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left hThetaNonneg) (fun _ => hNCubeLe)
    (fun v => GradedFlag.asympMonotone_pushed (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) modulus5
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) hShiftedAll hle q₁ hNFourth hPowerBound ζ hZeta5
  have h2 := TransferCertificate.le_smul hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + BlockIndex3.signedWeightSum fun _ : ProjectiveLineShells.IntegralProjectivePoint => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [BlockIndex3.signedWeightSum, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := TransferCertificate.le_of_close_right h2 (BandUpperComparison.smul_const_add_controlled _ _ _ _ _ ha hb _)
  rw [hZetaSpec] at h3
  refine TransferCertificate.le_mono_error2 h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hInvTenRLe : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c hCIndexLe sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 hONonneg (Nat.cast_nonneg _) ha0 hInvTenRLe

end ZetaTheory.DefectVanishesOn
