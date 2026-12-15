/- Reading edition
Assuming band approximants exist, finds thresholds so that swap hypotheses yield a
single-rectangle profile change between two positions, including a version for σ or the
identity.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.P.PerturbationDataMonotonicity
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.R.ResidueRepresentativesWithBoundedHouse
public import P.AuxiliaryBounds.P.PrimePowerSetupBounds
public import P.AuxiliaryBounds.B.BandIndicatorSwapConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PrimePowerSetupBounds

theorem rectangle_change_of_swap_sigma_or_one (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi')
      (automorphism : L ≃ₐ[ℚ] L), (automorphism = σ ∨ automorphism = 1) → singleRectangleChange (g := g) a x y automorphism lo hi →
      hi ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 → ∀ loAux : ℝ, g.β ≤ loAux → loAux ≤ lo' → lo ≤ lo' →
      hi' ≤ loAux * residuePrimePower p → hi' ≤ hi * residuePrimePower p →
    ∃ construction3 : ShiftedModelComparison I automorphism, construction3.D.lo = lo ∧ construction3.D.hi = hi ∧ construction3.E.lo = loAux ∧ construction3.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := exists_shift_data_threshold hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I automorphism hIntervalAux hInputCondition hD loAux
    hBetaLeLoAux hLoAuxLeLoPrime hlo hSPowLe3 hSmall24
  have hTwoLeC : 2 ≤ c := by omega
  obtain ⟨hΓ, hPrimeParameterBound, hLogQ, hTwoQ⟩ := gamma_lower_bound_and_prime_bounds K
  have hHundredLeCardBound : (100 : ℝ) ≤ cardBound := K.cardBound_ge_hundred
  have hOneLeCardBound : (1 : ℝ) ≤ cardBound := by linarith
  have hCardBoundLeT : cardBound ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hOneLeCardBound (by norm_num)
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTwoLeT : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.beta_pos
  have hLoPos3 : 0 < lo := lt_of_lt_of_le hβ I.halfLeLo
  have hLoAuxPos : 0 < loAux := lt_of_lt_of_le hβ hBetaLeLoAux
  have hTSqEqCardBoundPowSixty : sc.T ^ 2 = cardBound ^ 60 := by rw [K.T_eq, ← pow_mul]
  have hHiLeBetaTSq : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * cardBound ^ 2 := I.upperScaleNN_le_two_mul2
      _ ≤ g.β * cardBound ^ 60 := by gcongr <;> first | exact hOneLeCardBound | norm_num
      _ = g.β * sc.T ^ 2 := by rw [hTSqEqCardBoundPowSixty]
  have hHiAltLeBetaTSq : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * residuePrimePower p := hSmall24
      _ ≤ (g.β * cardBound ^ 2) * cardBound := by
          gcongr <;> first | exact I.upperScaleNN_le_two_mul2 | exact hLogQ | linarith [I.lo_le] | linarith
      _ = g.β * cardBound ^ 3 := by ring
      _ ≤ g.β * cardBound ^ 60 := by gcongr <;> first | exact hOneLeCardBound | norm_num
      _ = g.β * sc.T ^ 2 := by rw [hTSqEqCardBoundPowSixty]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTwoLeT
    linarith
  have hCardPowerNonneg : (0 : ℝ) ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p := by positivity
  obtain ⟨C, hFixedLeft, hFixedRight, c₀, ul, hUlSpec, hcard, hCardFormula, hCardLeT, hτ, hHouseBound⟩ := exists_residue_representatives K
  have hCardCastEqPow : (Fintype.card C : ℝ) = (underlyingPrime p : ℝ) ^ residueDegree3 p := by rw [hCardFormula]; push_cast; rfl
  have hSizeGrowth : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have hBetaLeBetaTSq : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ hOneLeT)
  obtain ⟨sumData, hSumHeight⟩ := TwoCoordinateReindexing.exists_merge_witness K (c := c) hcF hTwoLeC I.ok (by linarith [I.card]) I.exists_uniform_multiplier_of_lifts I.hxy hSizeGrowth automorphism
    le_rfl hBetaLeBetaTSq (interlace_of_singleRectangleChange hInputCondition) (band_gap_bound_of_window hInputCondition hOneLeT I.halfLeLo le_rfl (Or.inr rfl)) (eq_off_of_singleRectangleChange hInputCondition)
  have hUnitInterval : sumData.IntervalBounds2 lo hi := window_property_of_activity hSumHeight hInputCondition
  have hHiDivLoBound : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hLoPos3, hCardCastEqPow]
    calc hi ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 := hD
      _ = (underlyingPrime p : ℝ) ^ residueDegree3 p * (1 / 2) * lo := by ring
      _ ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * (1 - 1 / sc.T) * lo := by gcongr
  have hTauEqSigmaOrOne : sumData.τ = σ ∨ sumData.τ = 1 := by rw [hSumHeight.1]; exact hIntervalAux
  obtain ⟨D, hDData, -, hDLower, hDUpper, hDCoeffAux, hDCoeffRel⟩ := hR c hc w sc g K.hGood14 (OtherIndices2 x y) (RemainingCoordinates w AlgNumbers x y)
    (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) sumData ∅ (by simp) p lo hi I.halfLeLo I.lo_le hHiLeBetaTSq hUnitInterval C hHiDivLoBound c₀ ul hUlSpec
    hcard hCardLeT (hτ _ hTauEqSigmaOrOne).1 (hτ _ hTauEqSigmaOrOne).2 hHouseBound
  obtain ⟨intervalData2, hSE, hIntervalBounds⟩ := exists_perturbation_data_of_swap K hcF hTwoLeC I hlo
  have hAuxUnitInterval : intervalData2.IntervalBounds2 loAux hi' := fun m μ hm => ⟨le_trans hLoAuxLeLoPrime (hIntervalBounds m μ hm).1, (hIntervalBounds m μ hm).2⟩
  have hLoAltLeHiAlt : lo' ≤ hi' := swap_lo_le_hi K I
  have hHiAltDivLoAuxBound : hi' / loAux ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hLoAuxPos, hCardCastEqPow]
    calc hi' ≤ loAux * residuePrimePower p := hSPowLe3
      _ ≤ loAux * ((underlyingPrime p : ℝ) ^ residueDegree3 p / 2) := by gcongr; linarith
      _ = (underlyingPrime p : ℝ) ^ residueDegree3 p * (1 / 2) * loAux := by ring
      _ ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * (1 - 1 / sc.T) * loAux := by gcongr
  have hTauEqSigmaOrOne2 : intervalData2.τ = σ ∨ intervalData2.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, hEData, -, hELower, hEUpper, hCoeffAux, hCoeffRel⟩ := hR c hc w sc g K.hGood14 (OtherIndices2 x y) (RemainingCoordinates w AlgNumbers x y)
    (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) intervalData2 ∅ (by simp) p loAux hi' hBetaLeLoAux (le_trans hLoAuxLeLoPrime hLoAltLeHiAlt) hHiAltLeBetaTSq hAuxUnitInterval C
    hHiAltDivLoAuxBound c₀ ul hUlSpec hcard hCardLeT (hτ _ hTauEqSigmaOrOne2).1 (hτ _ hTauEqSigmaOrOne2).2 hHouseBound
  obtain ⟨zWitness, hZWitnessSpec, hz⟩ := K.good ν AlgNumbers pos I.hPosInjective (K.extension_of_admissible_moduli fun α => I.ok.2 (pos α))
  have hUpdatePosInjective : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases hWitness : v = α₀
    · rw [hu, hWitness]
    · subst hu
      rw [Function.update_self, Function.update_of_ne hWitness] at huv
      exact absurd ⟨v, huv.symm⟩ I.hYNotInRange
    · subst hWitness
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.hYNotInRange
    · rw [Function.update_of_ne hu, Function.update_of_ne hWitness] at huv
      exact I.hPosInjective huv
  obtain ⟨updatedZWitness, hUpdatedZWitnessSpec, hz'⟩ := K.good ν AlgNumbers (Function.update pos α₀ y) hUpdatePosInjective (K.extension_of_admissible_moduli fun α => I.ok.2 _)
  let construction3 : ShiftedModelComparison I automorphism :=
    { C := C
      hCardC3 := hCardFormula
      D := D
      hD := by rw [hDData]; exact hSumHeight
      E := E
      hE := by rw [hEData]; exact hSE
      hAuxEq5 := by rw [hCoeffAux, hDCoeffAux]
      hCoeffEq23 := by rw [hCoeffRel, hDCoeffRel]
      zWitness := zWitness
      hFamilyOnPositions := hZWitnessSpec
      hPartZeroOffRange := hz
      updatedZWitness := updatedZWitness
      hFamilyOnUpdatedPositions := hUpdatedZWitnessSpec
      hUpdatedPartZeroOffRange := hz' }
  exact ⟨construction3, hDLower, hDUpper, hELower, hEUpper⟩

end PrimePowerSetupBounds

theorem rectangle_change_of_swap (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'),
      singleRectangleChange (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * residuePrimePower p →
      hi * residuePrimePower p ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
    ∃ construction3 : ShiftedModelComparison I σ, construction3.D.lo = lo ∧ construction3.D.hi = hi ∧ construction3.E.lo = Real.exp g.η * hi ∧ construction3.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := PrimePowerSetupBounds.rectangle_change_of_swap_sigma_or_one hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I hInputCondition h1 h2 h3
  obtain ⟨-, hPrimeParameterBound, -, -⟩ := PrimePowerSetupBounds.gamma_lower_bound_and_prime_bounds K
  have hβ : 0 < g.β := g.beta_pos
  have hLoPos3 : 0 < lo := lt_of_lt_of_le hβ I.halfLeLo
  have hHiPos : 0 < hi := lt_of_lt_of_le hLoPos3 I.lo_le
  have hη : 0 < g.η := g.eta_pos
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have hExpNegEtaLeOne : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have hLoAltPos : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have hHiLeHiMulQ : hi ≤ hi * residuePrimePower p := le_mul_of_one_le_right hHiPos.le hPrimeParameterBound
  have hExpEtaHiLeLoAlt : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) hInputCondition
    (le_trans hHiLeHiMulQ h3) (Real.exp g.η * hi) ?_ hExpEtaHiLeLoAlt ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.halfLeLo I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left hHiPos.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left hLoAltPos.le hExpNegEtaLeOne
  · calc hi' ≤ hi * residuePrimePower p := h2
      _ ≤ Real.exp g.η * hi * residuePrimePower p := by gcongr; exact le_mul_of_one_le_left hHiPos.le he1

theorem rectangle_change_of_swap_variant (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'),
      singleRectangleChange (g := g) a x y 1 lo hi → lo ≤ lo' → residuePrimePower p * hi ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * residuePrimePower p →
    ∃ construction3 : ShiftedModelComparison I 1, construction3.D.lo = lo ∧ construction3.D.hi = hi ∧ construction3.E.lo = lo' ∧ construction3.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := PrimePowerSetupBounds.rectangle_change_of_swap_sigma_or_one hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I hInputCondition h1 h2 h3
  obtain ⟨-, hPrimeParameterBound, -, -⟩ := PrimePowerSetupBounds.gamma_lower_bound_and_prime_bounds K
  have hβ : 0 < g.β := g.beta_pos
  have hLoPos3 : 0 < lo := lt_of_lt_of_le hβ I.halfLeLo
  have hHiPos : 0 < hi := lt_of_lt_of_le hLoPos3 I.lo_le
  have hQNonneg : 0 ≤ residuePrimePower p := by linarith
  have hExpNegEtaLeOne : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.eta_pos])
  have hHiAltLeLoMulQ : hi' ≤ lo * residuePrimePower p := by
    calc hi' ≤ Real.exp (-g.η) * lo * residuePrimePower p := h3
      _ ≤ 1 * lo * residuePrimePower p := by gcongr
      _ = lo * residuePrimePower p := by ring
  refine H c hc cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) hInputCondition
    (le_trans (le_mul_of_one_le_left hHiPos.le hPrimeParameterBound) h2) lo' (le_trans I.halfLeLo h1) le_rfl h1 ?_ ?_
  · exact le_trans hHiAltLeLoMulQ (by gcongr)
  · exact le_trans hHiAltLeLoMulQ (by gcongr; exact I.lo_le)

end ZeroEstimates.Field.Quantitative2.LowerBound
