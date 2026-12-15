/- Reading edition
Uses finite averaging over parameters to advance a weighted approximation along a positive
path, increasing the error allowance by 2/S.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.R.RationalShiftApproximants
public import P.AuxiliaryBounds.S.SL2FamilyFiberInterpolationBound
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.F.FieldIntegerStepRescaling
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.T.ThresholdShiftChainBounds
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.AuxiliaryBounds.T.ThresholdParameterBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma exists_good_param_by_averaging {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : PrimeWeights2) (Good : Θ → Nat.Primes → Prop)
    (localValue : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ Good θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if Good θ P then localValue θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if Good θ P then localValue θ P else K) ≤ (1 + K) * o := by
  have hCardThetaPos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if Good θ P then localValue θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if Good θ P then localValue θ P else K) =
        (if Good θ P then localValue θ P else 0) + (if ¬ Good θ P then K else 0) := by
      intro θ
      by_cases h : Good θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ Good θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ Good θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ hCardThetaPos] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if Good θ P then localValue θ P else K) ≤ ∑ theta9 : Θ, (1 + K) * o := by
    have hSumConstError : ∑ theta9 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hSumConstError, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if Good θ P then localValue θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if Good θ P then localValue θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.weightSum3, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem Setup2.positive_path_step_bound (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (hStepDistLe : w.HasMeanWeightTransformBound ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (htZeroLeLam : t₀ ≤ lam)
    (hLamLowerBound : lam ≤ G)
    (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (hOneLeHn4 : Real.log Hn ≤ S) (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : IsDecreasingProfile i₀ om) (hOmLe : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (hStepBound23 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.ShiftChainCondition ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (hOneLeE4 : e' ≤ 3 / 2)
    (h : w.HasWeightedApprox ω S n (fun _ => ![om, om]) V B e') :
    w.HasWeightedApprox ω S n (fun _ => ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om]) V
      (B + S ^ 30 + 4 * w.supportedSet * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨hHundredLeS, hSPowLeG, hLogLe, hGPowLeLambda⟩ := hq
  have hω : w.Support2 ω := hreg.2.1
  have hCLeS : w.supportedSet ≤ S := hreg.scale_le_S
  have hc0 : 0 ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) w.card_index_le_scale
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hOneLeG : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have hGPos : 0 < G := by linarith
  obtain ⟨y, f, hy, hYAux, hFAux, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with hRhoDef7
  have hLogSigmaGSqNonneg : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have hFourLeRhoZero : 4 ≤ ρ₀ := by nlinarith
  have hRhoZeroUpper : ρ₀ ≤ 200 * S ^ 2 := ZeroEstimates.ThresholdParameterBounds.bandIndicator_eq_indicator hHundredLeS hOneLeG hLogLe hσ hSigmaLe3
  have ht' : w.ShiftChainCondition ω S n (fun _ => ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om]) V :=
    ThresholdShiftChain.shiftChain_thresholds w hGammaMeasurable2 hγ he₀ hi₀ hom hOmLe ht
  obtain ⟨Θ, _, _, D, hD⟩ := hStepDistLe om hom (fun i μ => by linarith [hOmLe i μ]) hStepBound23 hlip
  have hExistsEForEachP : ∀ P ∈ ω.S, ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V ∧
      (∑ θ, if (D θ).Good P then
          dist ((D θ).branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] E))
            (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! localPoint hPrimeData2 using hExistsEForEachP
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with hKEq
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := exists_good_param_by_averaging ω (fun θ P => (D θ).Good P)
    (fun θ P => dist ((D θ).branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] (localPoint P)))
      (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (hPrimeData2 P hP).2)
  set tZero := D θ with hDThetaDef
  have hOneLeTZero : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have hTZeroPos : 0 < t₀ := by linarith
  have hLamPos : 0 < lam := by linarith
  have hKMulTZeroEqLam : (tZero.k : ℝ) * t₀ = lam := tZero.pathIdentity
  have hKRealPos : 0 < (tZero.k : ℝ) := by
    by_contra hc
    have : (tZero.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hKMulTZeroEqLam
    linarith
  have hOneLeK : 1 ≤ tZero.k := by exact_mod_cast hKRealPos
  have hKLeG : (tZero.k : ℝ) ≤ G := by
    have : (tZero.k : ℝ) ≤ lam := by
      calc (tZero.k : ℝ) = tZero.k * 1 := by ring
        _ ≤ tZero.k * t₀ := by gcongr
        _ = lam := hKMulTZeroEqLam
    linarith
  have hOneLeHn : 1 ≤ Hn := by
    have hReadZero := tZero.read ⟨0, hOneLeK⟩
    have hle := tZero.houseBound3 ⟨0, hOneLeK⟩ 0 1
    by_contra hc
    have hHnZero : Hn = 0 := by omega
    have hHnRealZero : (Hn : ℝ) = 0 := by exact_mod_cast hHnZero
    have hz : NumberField.house ((tZero.mappedLift ⟨0, hOneLeK⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((tZero.mappedLift ⟨0, hOneLeK⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact hReadZero (by exact_mod_cast hz')
  obtain ⟨y', hy', hYNewSpec⟩ := w.exists_rat_shift_approx hreg hKLeG hσ hSigmaLe3 tZero.scaledPartitionFamily tZero.secondPath tZero.plus
    tZero.norm_le_of_boundedBy hy le_rfl hB
  set B' : ℝ := B + 2 * w.supportedSet * (σ + 1) + 40 * w.supportedSet * (S ^ 3 + ρ₀ + 1) * Real.log G with hBPrimeDef
  have hCoeTZeroNNReal : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ hTZeroPos.le
  have hTZeroNNRealNeZero : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at hCoeTZeroNNReal
    simp at hCoeTZeroNNReal
    linarith
  set ℓ : Fin tZero.k → w.W.M.F := fun v => t₀.toNNReal • y' v with hEllDef
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.smul4 (hy' v).1 t₀.toNNReal
    rw [hCoeTZeroNNReal] at this
    exact this
  have hStepComparison : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.smul_step_of_ne_zero hTZeroNNRealNeZero a
    rw [hCoeTZeroNNReal] at this
    exact this
  obtain ⟨hGCube, hDeltaBound, hδ1, hLogGCubeLe, hDeltaAux, -⟩ := ZeroEstimates.ThresholdParameterBounds.parameter_bounds_cube hHundredLeS hSPowLeG hLogLe hσ hSigmaLe3 hOneLeHn4 hKRealPos.le hKLeG
    hOneLeTZero hKMulTZeroEqLam hLamLowerBound hFourLeRhoZero hRhoZeroUpper hB₀ hB
  have hLamMulBLeGCube : lam * B' ≤ G ^ 3 :=
    ThresholdShiftChain.scaled_log_sum_le_cube hHundredLeS hSPowLeG hLogLe hσ hSigmaLe3 hc0 hCLeS hLamPos.le hLamLowerBound hFourLeRhoZero hRhoZeroUpper hB₀ hB
  have hOneLeShift : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have hSumTZeroMulBLeGCube : ∑ _v : Fin tZero.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hKMulTZeroEqLam]
    exact hLamMulBLeGCube
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hGPowLeLambda
  have hCLeGCube : w.supportedSet ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) hSPowLeG
    have : G ≤ G ^ 3 := le_self_pow₀ hOneLeG (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, hWOneSpec⟩ := fiber_interp_dist_bound w ω hGCube hω hCLeGCube hDeltaBound hδ1 hOneLeK tZero.mappedLift tZero.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (tZero.pairwise_first_rows_independent hvv')) hOneLeHn tZero.houseBound3 hLogGCubeLe tZero.read hy.fin hy.range hOneLeTZero
    hOneLeShift hℓ hStepComparison hDeltaAux hSumTZeroMulBLeGCube hΛ
  have hCoeLamInv : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ hLamPos.le]
  have hShiftAddOneEqRhoZero : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [hRhoDef7]; ring
  have hk' : (tZero.k : ℝ) = lam / t₀ := by rw [eq_div_iff hTZeroPos.ne']; exact hKMulTZeroEqLam
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with hWeightDef
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.supportedSet * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.smul4 hw₁ lam.toNNReal⁻¹
    rw [hCoeLamInv, hShiftAddOneEqRhoZero] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.of_radius_le h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) hOneLeTZero
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.supportedSet * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.supportedSet * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.supportedSet * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.supportedSet * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := ThresholdShiftChain.parameter_sum_le_pow30 hHundredLeS hc0 hCLeS hOneLeG hLogLe hσ hSigmaLe3 (by linarith) hLamLowerBound hFourLeRhoZero hRhoZeroUpper
      rw [hBPrimeDef]
      linarith
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hScaledEForEachP : ∀ P ∈ ω.S, w.Bounds5 P n (4 * tau2 S) (localPoint P) V := fun P hP =>
    ⟨(hPrimeData2 P hP).1.1, fun α => ((hPrimeData2 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if tZero.Good P then
      dist (tZero.branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] (localPoint P)))
        (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P))
    else K with hcDef6
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [hcDef6]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨hLower, hErrorBound, hUpper, hEstimateAux⟩ := ZeroEstimates.ThresholdParameterBounds.small_parameter_bounds2 (k := (tZero.k : ℝ)) hHundredLeS hSPowLeG ho ht₀ htZeroLeLam hKRealPos.le
    hKLeG hFourLeRhoZero hRhoZeroUpper
  have hSubUnitMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
  have hWTwoNormBound : ∀ P ∈ ω.S, norm2 (w.reduce2 P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.reduceAt_firstMoment_and_norm (hω hP) w₂).2]
    exact GenericFiberSampling.norm_le_of_bounded2 hSubUnitMassOne (by positivity) hw₂.range
  have hApproxDistBound : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P w₂) (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hYNewSpec hWOneSpec) hErrorBound ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.SubFamily := hω hP
    by_cases hNonDeg : tZero.Good P
    · set nd := tZero.branchSpace P with hBranchDef
      have hinj : Function.Injective nd := hNonDeg.1
      have hMapEqIota : ∀ a, w.reduceModPrime2 P a = w.ι P hSp a := fun a => by simp [Setup2.reduceModPrime2, hSp]
      have hMappedLiftVanishes : ∀ v, firstRowForm (w.ι P hSp) (tZero.mappedLift v) (LocalModels.point2 (nd v)) = 0 := by
        intro v
        simp only [hBranchDef, ModularBranchData.branchSpace, hMapEqIota]
        split_ifs with hTopLeftEq2
        · simp [firstRowForm, LocalModels.point2, hTopLeftEq2]
        · simp [firstRowForm, LocalModels.point2]
          field_simp
          ring
      have hs : ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) ∉ Set.range nd := by
        rintro ⟨v, hWitness⟩
        exact hNonDeg.2 v hWitness
      have hModelZeroFst : (LocalModels.point2 ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))).1 = 0 := by simp [LocalModels.point2]
      have hFamilyAtIndex : ∀ (coeffs8 : Fin tZero.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then coeffs8 h.choose else 0) (nd v) = coeffs8 v := by
        intro coeffs8 v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg coeffs8 (hinj hex.choose_spec)
      set mm := w.toBase5.coneSum2 P n ![om, om] (localPoint P) with hMm
      set L₁ : Fin tZero.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.reduce2 P y ⊞₂ (w.A.res P).F (tZero.scaledPartitionFamily v)) ⊞₂ (w.A.res P).F (tZero.secondPath v)) with hPathSumDef
      set L₂ : Fin tZero.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (tZero.scaledPartitionFamily v)) ⊞₂ (w.A.res P).F (tZero.secondPath v)) with hLTwoDef
      set z₁ : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with hZOneDef
      set z₂ : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with hZTwoDef
      have hZOneAtNode : ∀ v, z₁ (nd v) = L₁ v := hFamilyAtIndex L₁
      have hZTwoAtNode : ∀ v, z₂ (nd v) = L₂ v := hFamilyAtIndex L₂
      have hScaledInterpDef : tZero.branchAverage P (w.A.res P) mm =
          lam.toNNReal⁻¹ • supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) := rfl
      have hZOneEstimate := h2 hSp nd hinj hMappedLiftVanishes _ hs hModelZeroFst z₁
      have hA : ∑ v, dist (w.reduce2 P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin tZero.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hZOneAtNode v]
        simp only [hEllDef, hPathSumDef, Setup2.prime_reduction_smul, MetricCone.dist_smul_smul, hCoeTZeroNNReal]
        exact mul_le_mul_of_nonneg_left (h1 v) hTZeroPos.le
      have hB0 : ∑ v, (z₁ (nd v)).mean2 = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [hZOneAtNode v]
        simp only [hPathSumDef, Filtration2.degree_smul, Filtration2.degree_box, (w.reduceAt_firstMoment_and_norm hSp y).1, hy.mean,
          (EquivariantModel.degree_norm_embed (w.A.res P) (tZero.plus v).1).1, (EquivariantModel.degree_norm_embed (w.A.res P) (tZero.plus v).2).1]
        simp
      have hC : dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₁ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)))
          (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤
          ∑ _v : Fin tZero.k, t₀ * f P := by
        refine (dist_supportFiberLimit_le _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hZOneAtNode v, hZTwoAtNode v]
        simp only [hPathSumDef, hLTwoDef]
        refine (MetricCone.dist_smul_smul t₀.toNNReal _ _).le.trans ?_
        rw [hCoeTZeroNNReal]
        refine mul_le_mul_of_nonneg_left ?_ hTZeroPos.le
        refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (localPoint P) (hPrimeData2 P hP).1
      have hSumScaledError : ∑ _v : Fin tZero.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hKMulTZeroEqLam]
      have hSumScaledF : ∑ _v : Fin tZero.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hKMulTZeroEqLam]
      rw [hB0, abs_zero] at hZOneEstimate
      have hWOneInterpDistLe : dist (w.reduce2 P w₁)
          (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * tZero.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.reduce2 P w₁)
          (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₁ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)))
          (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)))
        linarith
      have hWTwoDistEq : dist (w.reduce2 P w₂) (tZero.branchAverage P (w.A.res P) mm) =
          lam⁻¹ * dist (w.reduce2 P w₁)
            (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))) := by
        rw [hWeightDef, Setup2.prime_reduction_smul, hScaledInterpDef, MetricCone.dist_smul_smul, hCoeLamInv]
      have hInvLamMulExpansion : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * tZero.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have hWTwoDistLe : dist (w.reduce2 P w₂) (tZero.branchAverage P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hWTwoDistEq, ← hInvLamMulExpansion]
        exact mul_le_mul_of_nonneg_left hWOneInterpDistLe (inv_nonneg.mpr hLamPos.le)
      have hCEq7 : c P = dist (tZero.branchAverage P (w.A.res P) mm)
          (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P)) := by
        simp only [hcDef6]
        exact if_pos hNonDeg
      have := dist_triangle (w.reduce2 P w₂) (tZero.branchAverage P (w.A.res P) mm)
        (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P))
      rw [hCEq7]
      linarith
    · have hm := w.model_norm_le_sq ht' hP (hPrimeData2 P hP).1.1
      have hd : dist (w.reduce2 P w₂) (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P)) ≤
          norm2 (w.reduce2 P w₂) + norm2 (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] (localPoint P)) := by
        unfold norm2
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have hCEq7 : c P = K := by simp only [hcDef6, hNonDeg, if_false]
      have := hWTwoNormBound P hP
      have := hYAux P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [hCEq7, hKEq]
      linarith
  have hWeightedSumLe : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have hErrorLeInvS : (1 + K) * o ≤ 1 / S := by rw [hKEq]; exact hLower
    linarith
  have hErrorSumLeSAddOne : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.rational_approx_of_local_closeness hreg ht' hw₂ hEstimateAux localPoint hScaledEForEachP (fun P => add_nonneg (hYAux P) (hc0 P)) hErrorSumLeSAddOne hWeightedSumLe hApproxDistBound
  convert hfin using 1
  ring

end ZeroEstimates.Field.Quantitative2
