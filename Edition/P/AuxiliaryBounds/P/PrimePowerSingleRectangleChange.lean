/- Reading edition
Derives basic prime-power scale bounds and establishes single rectangle change estimates
for admissible graded families under the band approximant existence hypothesis.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.S.ShiftedModelsAndSingleRectangleChanges
public import P.AuxiliaryBounds.P.PowerArithmeticForGramComparison
public import P.AuxiliaryBounds.I.IteratedFrobeniusCoordinateBounds
public import P.AuxiliaryBounds.P.PairedSphereCapBounds
public import P.ZeroEstimates.S.SphereCapNumericalErrorBounds
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.L.LocalExpansionDegreeBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RectangleChangeEstimates

theorem prime_power_setup_scale_bounds {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (hc : 1 ≤ c) :
    100 ≤ cardBound ∧ 2 ≤ g.β ∧ 1 ≤ residuePrimePower p ∧ residuePrimePower p ≤ cardBound ∧ cardBound⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.cardBound_ge_hundred
  have hOneLeBase : (1 : ℝ) ≤ cardBound := by linarith
  have hBoundLeT : cardBound ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hOneLeBase (by norm_num)
  have hOneLeT : (1 : ℝ) ≤ sc.T := hOneLeBase.trans hBoundLeT
  have hβ : sc.T ^ c ≤ g.β := K.hGood14.1.2.2.2.1
  have hTLeTPowC : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hP1 : (1 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : residueDegree3 p ≤ Fintype.card w.D := by
    have h1 := (absNorm_eq_pow_and_degree_bounds p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.toLocalExpansionData.card_index_eq_finrank3
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.eta_pos, g.etaLe2.trans (by norm_num)⟩
  calc residuePrimePower p = (underlyingPrime p : ℝ) ^ (residueDegree3 p - 1) := rfl
    _ ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ cardBound := K.prime_pow_card_le

end RectangleChangeEstimates

theorem single_rectangle_change_of_graded (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      ∀ hPosSpec : K.IsAdmissibleProfileFamily AlgNumbers a, (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * cardBound ^ 2 →
      K.IsAdmissibleModulus4 (AlgNumbers x) → K.IsAdmissibleModulus4 (AlgNumbers y) → (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.IsAdmissibleModulus4 (AlgNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      singleRectangleChange (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * residuePrimePower p →
      hi * residuePrimePower p ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
      pairing2 (w.restrictValue p (Λ.point2 X))
               (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 (pos α))
                 fun α => X (pos α))) ≤
        pairing2 (w.restrictValue p (Λ.point2 X))
          (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 _)
            fun α => X (Function.update pos α₀ y α))) + cardBound ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := single_rectangle_change_of_band_aux hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ hBetaLeLo
    hLoLeHi3 hhi hSx hSum7 hSizeGrowth pos hpos hNValid α₀ hα₀ hy lo' hi' hComparison3 hInputCondition hLoPrimeSpec hRange19 hq
  obtain ⟨σ₀, _, _, Nodes, _, _, Grid, _, _, N, _, moduli3, _, C, _, _, S, hT, hC, hΦ, hu, hu', hTauD2, hTauE, hSigmaEq9, hDEq9,
    hLevelEq3, hELoLe, hLoEq3⟩ := hB c hc cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ
    hBetaLeLo hLoLeHi3 hhi hSx hSum7 hSizeGrowth pos hpos hNValid α₀ hα₀ hy lo' hi' hComparison3 hInputCondition hLoPrimeSpec hRange19 hq
  obtain ⟨hBetaUpper4, hSecond13, hPrimeParameterBound, hPLe9, hTRange2, hEtaPos14, hEtaLe⟩ := RectangleChangeEstimates.prime_power_setup_scale_bounds K (by omega)
  have hLoPos3 : 0 ≤ lo := by linarith
  have hTwoLeHi : 2 ≤ hi := by linarith
  have hTPos4 : 0 < cardBound := by linarith
  have hQPos9 : 0 ≤ residuePrimePower p := by linarith
  have hτ : S.E.frame4.τ = S.D.frame4.τ := hTauE.trans hTauD2.symm
  have hOneLeExpEta : 1 ≤ Real.exp g.η := Real.one_le_exp hEtaPos14.le
  have hExpEtaLeCardBound : Real.exp g.η ≤ cardBound :=
    (Real.exp_le_exp.mpr hEtaLe).trans (by linarith [Real.exp_one_lt_d9])
  have hPowLe44 : cardBound ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBetaPos5 : 0 ≤ g.β := by linarith
  have hProdLe18 : residuePrimePower p * hi ≤ g.β * cardBound ^ 3 := by
    calc residuePrimePower p * hi ≤ cardBound * (g.β * cardBound ^ 2) := mul_le_mul hPLe9 hhi (by linarith) hTPos4.le
      _ = g.β * cardBound ^ 3 := by ring
  set loNN : ℝ≥0 := lo.toNNReal with hLoNNDef
  set HI : ℝ≥0 := (residuePrimePower p * hi).toNNReal with hHiNNDef
  have hLoCoe3 : (loNN : ℝ) = lo := Real.coe_toNNReal _ hLoPos3
  have hPreserve2 : (HI : ℝ) = residuePrimePower p * hi := Real.coe_toNNReal _ (mul_nonneg hQPos9 (by linarith))
  have hOneLeHI : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, hPreserve2, NNReal.coe_one]; nlinarith
  have hLoUpper2 : (loNN : ℝ) ≤ g.β * S.cardBound ^ 2 := by rw [hLoCoe3, hT]; linarith
  have hIndexJ := S.satisfies_cap_bounds_of_le hτ loNN HI (by rw [hLoCoe3, hSigmaEq9]) hLoUpper2 hOneLeHI
    (by rw [hPreserve2, hDEq9]; exact le_mul_of_one_le_left (by linarith) hPrimeParameterBound)
    (by rw [hPreserve2]; exact hProdLe18.trans (mul_le_mul_of_nonneg_left hPowLe44 hBetaPos5))
  have hJump := S.gram_base_le_gram_add_error S.D.currentChainFiltration loNN HI S.D.baseAndLeftWeightMass S.D.hDigitSumMem hIndexJ (by rw [hLoCoe3]; exact hBetaLeLo) hLoUpper2 (by rw [hLoCoe3, hLevelEq3])
    (by rw [hLoCoe3, hELoLe]; exact hLoLeHi3.trans (le_mul_of_one_le_left (by linarith) hOneLeExpEta)) hOneLeHI
    (by rw [hPreserve2, hLoEq3, mul_comm]; exact hRange19)
    (by rw [hPreserve2]; exact hProdLe18.trans (mul_le_mul_of_nonneg_left hPowLe44 hBetaPos5)) (by rw [hPreserve2, hT]; exact hProdLe18)
    (by rw [hPreserve2, hLoCoe3, hC, mul_comm (residuePrimePower p) hi]; exact_mod_cast hq)
  have hswap := S.gram_coord_le_reduce_add hτ (by rw [hT]; exact hTRange2) hEtaLe
    (by rw [hDEq9, hELoLe, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [hELoLe, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [hELoLe, hT]
      calc Real.exp g.η * hi ≤ cardBound * (g.β * cardBound ^ 2) := mul_le_mul hExpEtaLeCardBound hhi (by linarith) hTPos4.le
        _ = g.β * cardBound ^ 3 := by ring)
  have hcomm : pairing2 S.D.currentChainFiltration S.E.currentChainFiltration = pairing2 S.E.currentChainFiltration S.D.currentChainFiltration := by unfold MetricCone.pairing2; rw [dist_comm]; ring
  have h2 := two_mul_zpow_neg31_le_zpow_neg30 (cardBound := cardBound) (by linarith)
  have key : pairing2 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ pairing2 (S.Φ S.D.c₀) (w.restrictValue p S.u') + cardBound ^ (-30 : ℤ) := by
    rw [hT] at hJump hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem exists_single_rectangle_change_bound (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      ∀ hPosSpec : K.IsAdmissibleProfileFamily AlgNumbers a, (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * cardBound ^ 2 →
      K.IsAdmissibleModulus4 (AlgNumbers x) → K.IsAdmissibleModulus4 (AlgNumbers y) → (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.IsAdmissibleModulus4 (AlgNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      singleRectangleChange (g := g) a x y 1 lo hi → lo ≤ lo' → residuePrimePower p * hi ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * residuePrimePower p →
      pairing2 (w.restrictValue p (Λ.point2 X))
               (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 (pos α))
                 fun α => X (pos α))) ≤
        pairing2 (w.restrictValue p (Λ.point2 X))
          (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 _)
            fun α => X (Function.update pos α₀ y α))) + cardBound ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := single_rectangle_change_of_band hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ hBetaLeLo
    hLoLeHi3 hhi hSx hSum7 hSizeGrowth pos hpos hNValid α₀ hα₀ hy lo' hi' hComparison3 hInputCondition hLoHiCompare hq hRange19
  obtain ⟨σ₀, _, _, Nodes, _, _, Grid, _, _, N, _, moduli3, _, C, _, _, S, hT, hC, hΦ, hu, hu', hTauD2, hTauE, hSigmaEq9, hDEq9,
    hLevelEq3, hELoLe, hLoEq3, hQ⟩ := hB c hc cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ
    hBetaLeLo hLoLeHi3 hhi hSx hSum7 hSizeGrowth pos hpos hNValid α₀ hα₀ hy lo' hi' hComparison3 hInputCondition hLoHiCompare hq hRange19
  obtain ⟨hBetaUpper4, hSecond13, hPrimeParameterBound, hPLe9, hTRange2, hEtaPos14, hEtaLe⟩ := RectangleChangeEstimates.prime_power_setup_scale_bounds K (by omega)
  have hLoPos3 : 0 ≤ lo := by linarith
  have hTwoLeLo : 2 ≤ lo := by linarith
  have hTPos4 : 0 < cardBound := by linarith
  have hQPos9 : 0 ≤ residuePrimePower p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hEtaPos14.le)
  have hExpNegEtaLower : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.etaLe2]
  have hPowLe44 : cardBound ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBetaPos5 : 0 ≤ g.β := by linarith
  have hProdLe18 : residuePrimePower p * hi ≤ g.β * cardBound ^ 3 := by
    calc residuePrimePower p * hi ≤ cardBound * (g.β * cardBound ^ 2) := mul_le_mul hPLe9 hhi (by linarith) hTPos4.le
      _ = g.β * cardBound ^ 3 := by ring
  set loNN : ℝ≥0 := lo.toNNReal with hLoNNDef
  have hLoCoe3 : (loNN : ℝ) = lo := Real.coe_toNNReal _ hLoPos3
  have hLoUpper2 : (loNN : ℝ) ≤ g.β * S.cardBound ^ 2 := by rw [hLoCoe3, hT]; linarith
  have hIndexJ := S.iterated_coord_profile_bound hTauD2 hQ loNN (by rw [hLoCoe3, hSigmaEq9]) hLoUpper2 (by rw [hDEq9]; linarith)
  rw [hDEq9] at hIndexJ
  set HI : ℝ≥0 := (residuePrimePower p * hi).toNNReal with hHiNNDef
  have hPreserve2 : (HI : ℝ) = residuePrimePower p * hi := Real.coe_toNNReal _ (mul_nonneg hQPos9 (by linarith))
  have hOneLeHI : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, hPreserve2, NNReal.coe_one]; nlinarith
  have hExpNegEtaLoMulLe : Real.exp (-g.η) * lo * residuePrimePower p ≤ residuePrimePower p * hi := by
    calc Real.exp (-g.η) * lo * residuePrimePower p ≤ 1 * hi * residuePrimePower p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem hLoLeHi3 hLoPos3 zero_le_one) hQPos9
      _ = residuePrimePower p * hi := by ring
  have hJump := S.gram_base_le_gram_add_error S.iteratedCoord loNN HI S.D.baseAndLeftWeightMass S.D.hDigitSumMem hIndexJ (by rw [hLoCoe3]; exact hBetaLeLo) hLoUpper2 (by rw [hLoCoe3, hLevelEq3])
    (by rw [hLoCoe3, hELoLe]; exact hLoHiCompare) hOneLeHI
    (by rw [hPreserve2, hLoEq3]; exact hRange19.trans hExpNegEtaLoMulLe)
    (by rw [hPreserve2]; exact hProdLe18.trans (mul_le_mul_of_nonneg_left hPowLe44 hBetaPos5)) (by rw [hPreserve2, hT]; exact hProdLe18)
    (by rw [hPreserve2, hLoCoe3, hC]; exact_mod_cast hq)
  have hswap := S.gram_iterated_coord_le hTauD2 hQ (by rw [hT]; exact hTRange2) hEtaLe (by rw [hLoEq3, hSigmaEq9]; exact hRange19)
    (by
      rw [hSigmaEq9]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 hPrimeParameterBound)
    (by
      rw [hSigmaEq9, hT]
      calc Real.exp (-g.η) * lo * residuePrimePower p ≤ 1 * (g.β * cardBound ^ 2) * cardBound :=
            mul_le_mul (mul_le_mul hem (hLoLeHi3.trans hhi) hLoPos3 zero_le_one) hPLe9 hQPos9 (by positivity)
        _ = g.β * cardBound ^ 3 := by ring)
  have hcomm : pairing2 (w.restrictValue p S.u') (S.Φ S.D.c₀) = pairing2 (S.Φ S.D.c₀) (w.restrictValue p S.u') := by
    unfold MetricCone.pairing2; rw [dist_comm]; ring
  have h2 := two_mul_zpow_neg31_le_zpow_neg30 (cardBound := cardBound) (by linarith)
  have key : pairing2 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ pairing2 (S.Φ S.D.c₀) (w.restrictValue p S.u') + cardBound ^ (-30 : ℤ) := by
    rw [hT] at hJump hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end ZeroEstimates.Field.Quantitative2.LowerBound
