/- Reading edition
Integer-lift version proving that, for large c, profiles evaluated on shifts X + 6Y and X
+ 2Y satisfy the estimate with height l·Lᶜ and error 650/S.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.AuxiliaryBounds.S.SamplingParameterEstimates
public import P.AuxiliaryBounds.D.DecodingStepWithLogarithmicGrowthLoss
public import P.AuxiliaryBounds.I.IntegerStepRescaling
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

attribute [-instance] AuxiliaryTheory.EffectiveMixedShimuraModelForm.instFactPrimeValNat_p

set_option maxHeartbeats 800000

theorem Setup2.exists_exponent_for_pair_of_shifts (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l η : ℝ) (q₁ modBound : ℕ)
    [NeZero q₁] [NeZero modBound] (U : ℝ → ℝ≥0) (X : SampleDomain → ZMod q₁) (Y : SampleDomain → ZMod modBound)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ modBound) →
    (modBound : ℝ) * S ^ 40 ≤ q₁ → Uniform2 (pair2 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.digitCone P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.HasWeightedApprox ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => lift2 (shift2 X fun ω => 6 * lift2 Y ω)) (fun _ => lift2 (shift2 X fun ω => 2 * lift2 Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ modBound _ _ U X Y f g hreg hL2 hLogSLe hLogP hLc hLogLeS hSl hGScale hScaleLower hScaleUpper hEta hEtaEstimate hLogTwo hPIn
    hq₁ hSecondDenomLower hPrimeAux3 hXY hUMeasurable hUnitNondegenerate hfg hUniform10
  obtain ⟨hHundredLeS, hSLeG, hLogLe, hGPowLeLambda⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hEllPos : 0 < l := by linarith
  have hOneLeL : 1 ≤ L := by linarith
  have hSqrtSLeS : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have hLLeS : L ≤ S := by linarith
  have hFortyThousandLeS : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have hSLeS60 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have hSLeL : S ≤ l := hSLeS60.trans hSl
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have hLogEllLeL : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(hPIn P₀ hP₀).2]
    exact (Real.log_le_log hEllPos h1).trans (hLogP P₀ hP₀)
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (hLogP P hP).trans hLLeS
  have hn3 : ∀ v : Fin 3, interpolationNodes v ≤ 6 := by
    intro v; fin_cases v <;> simp [interpolationNodes]
  have hPrimeData : ∀ P : Nat.Primes, ∃ E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → Uniform2 (pair2 E₆ E') ∧
      Indep E' (pair2 (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) E₆) ∧
      prob (fun ω => E₆ ω ≠ project2 ((P : ℕ) ^ 1) (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω) +
        prob (fun ω => E' ω ≠ project2 ((P : ℕ) ^ 1) (lift2 Y) ω) + 12 * (modBound : ℝ) / q₁ ≤ tau2 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hPLower := (hPIn P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have hOneLeS60 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have hOneLeSTwenty : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have hPNonneg : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have hPLeQ1 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have hPLeQ : (P : ℕ) ^ 1 ≤ modBound := by
        have h1 := hSecondDenomLower P hP
        have h2 : (P : ℝ) ≤ modBound := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨auxSet, A', hu, hi, hAuxSetSpec, h'⟩ := exists_indep_six_shift_residues hXY ((P : ℕ) ^ 1) hPLeQ1 hPLeQ
      have hCastPos : (0 : ℝ) < modBound := by
        have : (0 : ℕ) < modBound := Nat.pos_of_ne_zero (NeZero.ne modBound)
        exact_mod_cast this
      refine ⟨auxSet, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at hAuxSetSpec h'
      exact SamplingBounds.error_terms_le_tau hHundredLeS hPNonneg hCastPos hAuxSetSpec h' (hq₁ P hP) (hSecondDenomLower P hP) hPrimeAux3
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using hPrimeData
  have hRegular : HasUniformProfileBounds ω S 1 fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U :=
    ShearApproximation2.isBoundedBy_singleLayer (γ := fun _ => U) hS1 hS1 hLogPLeS fun _ _ => ⟨hUMeasurable, fun μ => by exact_mod_cast hUnitNondegenerate μ⟩
  have hExistsYWeights : ∀ v : Fin 3, ∃ (y : w.A.M.F) (degree5 : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ degree5 P) ∧
      ∑ P ∈ ω.S, ω.w P * degree5 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1),
        Bounds5 (tau2 S) E (fun _ => lift2 (shift2 X fun ω => ((interpolationNodes v : ℕ) : ℤ) * lift2 Y ω)) →
        dist (w.A.restrictValue P y) (w.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U) E) ≤ degree5 P := by
    intro v
    have hV := hUniform10 (fun _ => shift2 X fun ω => ((interpolationNodes v : ℕ) : ℤ) * lift2 Y ω)
      (ShearApproximation2.nondegenerate_const_index (ShearApproximation2.nondegenerate_shear hXY _))
    have ht : ShiftChainCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U)
        (fun _ => lift2 (shift2 X fun ω => ((interpolationNodes v : ℕ) : ℤ) * lift2 Y ω)) :=
      ShearApproximation2.shift_chain_of_primewise_bounds hRegular (fun _ => ShearApproximation2.loc_integer_lift_shear hXY.1 _) fun P hP =>
        ⟨_, ShearApproximation2.shear_bounds_of_six hXY (hE P hP).1 (hE P hP).2.2 (interpolationNodes v) (hn3 v)⟩
    have hNondegPrime : ∀ P ∈ ω.S, ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1), (Uniform2 fun o α => E α o) →
        norm2 (w.coneSum2 P 1 ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) P) E) ≤ √L := by
      intro P hP E hE2
      have h := w.norm_cone_sum_le P (hPIn P hP).1 (fun _ => isDecreasingProfile_singleLayer hUMeasurable ⟨1, hUnitNondegenerate⟩) (ϱ := 1)
        (fun _ μ _ => by simp [singleLayerProfile, hUnitNondegenerate μ]) hE2
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (hLogP P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr hOneLeL
    have hSqrtLLeSq : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.truncate2 hreg ht he hν hSqrtLLeSq hNondegPrime
  choose y degree5 hyR hErrorNonneg19 hfe hfd using hExistsYWeights
  obtain ⟨radius, hR'⟩ := SamplingBounds.sqrt_log_radius_bounds (S := S) hL2 hS1 hLogSLe
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with hRPrimeDef2
  have hScaledYRat : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.smul4 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hEllPos.le] at h
  obtain ⟨approximation, hap, hH, hp, hoff, hApproxSpec⟩ := ShearApproximation2.sample_shears_properties
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSLeG
  have hHundredLeG : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans hSLeG)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have hLogSixLeG : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hL4Eq : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hEllPos.le
    push_cast
    nlinarith
  have hLPowLeL : L ^ c₀ ≤ l := (pow_le_pow_right₀ hOneLeL (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans hSLeL)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLPowLeL hEllPos.le) hEllPos.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hGPowLeLambda
  obtain ⟨w₀, hw₀, hM⟩ := dist_reduce_supportFiberLimit_le w.additionLawsExistIff ω hHundredLeG hδ hδ1 (fun v => ShearApproximation2.shearMatrix5 (interpolationNodes v))
    approximation hap hH hp hoff (by norm_num) hLogSixLeG hApproxSpec hScaledYRat hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.smul4 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (SamplingBounds.weighted_sum_le_pow_succ hL2 hLogTwo hLogEllLeL radius hR')⟩
  have hRadiusEstimate := SamplingBounds.scaled_radius_le_pow_seven (l := l) hHundredLeS hLLeS (by linarith) hR'
  have hUniformTauEstimate : ∀ τ, tau2 S ≤ τ → ∀ P ∈ ω.S,
      Bounds5 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => lift2 (shift2 X fun ω => 6 * lift2 Y ω))
          (fun (_ : Unit) => lift2 (shift2 X fun ω => 2 * lift2 Y ω))) := by
    intro τ hτ P hP
    have h := (ShearApproximation2.shear_two_bounds_and_indep hXY (hPIn P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : HasUniformProfileBounds ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using hLogPLeS P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact isDecreasingProfile_singleLayer (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact isDecreasingProfile_singleLayer (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, singleLayerProfile] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : ShiftChainCondition ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun (_ : Unit) => lift2 (shift2 X fun ω => 6 * lift2 Y ω))
        (fun (_ : Unit) => lift2 (shift2 X fun ω => 2 * lift2 Y ω))) :=
    ShearApproximation2.shift_chain_of_primewise_bounds hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact ShearApproximation2.loc_integer_lift_shear hXY.1 6
      · exact ShearApproximation2.loc_integer_lift_shear hXY.1 2) fun P hP => ⟨_, hUniformTauEstimate _ le_rfl P hP⟩
  have hTauLe4Tau : tau2 S ≤ 4 * tau2 S := by
    have : 0 ≤ tau2 S := by unfold tau2; positivity
    linarith
  have hWeightedSumLe : ∑ P ∈ ω.S, ω.w P * ∑ v, degree5 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * degree5 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have hErrLe : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := hSl
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hEllPos]
    have hMulLeSeven : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have hEqSeven : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have hReductionDistEstimate : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.A.restrictValue P (l⁻¹.toNNReal • w₀))
      (w.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, degree5 v P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl fun P hP hQ => ?_
    have h := SamplingBounds.cone_pair_reduction_bound w (hPIn P hP).1 hLogTwo hUMeasurable hUnitNondegenerate (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => degree5 v P)
      (fun v => hfd v P hP _ (ShearApproximation2.shear_bounds_of_six hXY (hE P hP).1 (hE P hP).2.2 (interpolationNodes v) (hn3 v))) hQ
    linarith
  have hfin := w.rational_approx_of_local_closeness hreg ht hyw hRadiusEstimate
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => hUniformTauEstimate _ hTauLe4Tau P hP) (g := fun P => ∑ v, degree5 v P)
    (fun P => Finset.sum_nonneg fun v _ => hErrorNonneg19 v P) he hWeightedSumLe hReductionDistEstimate
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end ZeroEstimates
