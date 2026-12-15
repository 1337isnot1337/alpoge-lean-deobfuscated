/- Reading edition
States that for a primitive integral generator with distinct conjugates avoiding 1, 2 and
3, a uniform positive constant exists making the binomial cone points close to rational
points for every compatible base datum.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.S.SupportFiberLimitDistanceEstimate
public import P.Zeta.T.ThreePointTiltedConeInterpolation
public import P.Zeta.S.ShiftedIndicatorProfileProperties
public import P.Zeta.B.BinomialConeScalingAndMoment
public import P.Zeta.E.EventualSeparationOfGaloisReductions
public import P.Zeta.G.GlobalNormFromLocalCoordinates
public import P.Zeta.D.DecreasingStageWeightProfiles
public import P.Zeta.I.IntegerShearChartMatrices
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.C.CombinedGoodPointReductionBounds
public import P.ZeroEstimates.S.ScaledIntegerStepApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem saturated_of_lift_base (w₀ : Setup2 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (hAvoidSmall : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Setup2 L, w.toLocalExpansionData = w₀.toLocalExpansionData →
    ∀ {ω : PrimeWeights2} {S G : ℝ}, w.GrowthScale ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, UnitIntervalModel ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], PrimePowersSmallRelativeToModulus ω S n q₂ →
    w.SizeParams ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)),
      Uniform2 (fun o i => E i o) → norm2 (binomialConePoint w P n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      ControlledApprox w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      ControlledApprox w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i) (fun P _ => w.evalOrZero P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, hCOnePos, hC₁⟩ := RenamingEquivariance.eventually_conjugate_reduction_ne hAvoidSmall
  obtain ⟨diagonalEqualizer, hHs⟩ := ShearChartMatrices.exists_galois_house_bound ϖ
  obtain ⟨centralizerBound, hCentNonneg, hCBound⟩ := Scatter.exists_nonneg_expansion_bound w₀.toLocalExpansionData 3 3 diagonalEqualizer
  have hCf : 4 * centralizerBound + 1 ≤ max C₁ (4 * centralizerBound + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * centralizerBound + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg hCP n N k M r f h η c₀ hc₀ hcZeroLeOne hcard hrAux β₀ hJoin hSSpec hhLeG q₂ _ hPowLe hMemAll R B e δ ν
    hR1 hRS hGLarge2 he0 he1 hDeltaLower3 hDeltaLe11 hNuNonneg6 hν hControlledApprox τ
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hSPowLeG : S ^ 50 ≤ G := hreg.1.2.1
  have hGPowLeLambda : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.Support2 ω := hreg.2.1
  have hDPowLeS : w.supportedSet ^ 10 ≤ S := hreg.2.2
  have hOneLeD : (1 : ℝ) ≤ w.supportedSet := le_trans (by norm_num) w.growthBound4.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSLePow : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have hSLeG3 : S ≤ G := hSLePow.trans hSPowLeG
  have hHundredLeG : (100 : ℝ) ≤ G := hHundredLeS.trans hSLeG3
  have hOneLeG : (1 : ℝ) ≤ G := by linarith
  have hDLeS : w.supportedSet ≤ S := (le_self_pow₀ hOneLeD (by norm_num)).trans hDPowLeS
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have hOneLeH : (1 : ℝ) ≤ h := hJoin.2.2.2.2.2.2.1
  have hhPos : 0 < h := by linarith
  have hn1 : 1 ≤ n := hJoin.2.2.1
  have hcZeroRealPos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcZeroLeOne3 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast hcZeroLeOne
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hHundredLeS
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg hhPos.le hcZeroRealPos.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg hcZeroRealPos.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, hhPos.le⟩ with ha
  have htDef : (t : ℝ) = h / c₀ := rfl
  have htPrimeDef2 : (t' : ℝ) = c₀ / (3 * h) := rfl
  have haCoe : (a : ℝ) = h := rfl
  have haPos : 0 < a := NNReal.coe_pos.mp hhPos
  have htMulCZero : t * c₀ = a := NNReal.eq (by push_cast [htDef, haCoe]; field_simp)
  have htPrimeMulThreeA : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [htPrimeDef2, haCoe]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [htDef, htPrimeDef2]; field_simp; try ring
  have hhLeT : h ≤ (t : ℝ) := by rw [htDef]; exact le_div_self hhPos.le hcZeroRealPos hcZeroLeOne3
  have hHundredLeSTwelve : (100 : ℝ) ≤ S ^ 12 := le_trans hHundredLeS (le_self_pow₀ hS1 (by norm_num))
  have hTwoLeT : (2 : ℝ) ≤ t := by linarith
  have hTLeG : (t : ℝ) ≤ G := hhLeG
  have htPrimeLeThird : (t' : ℝ) ≤ 1 / 3 := by
    rw [htPrimeDef2, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z hZ
  have hRatExists : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.conjugatesNearResidues P n (tau2 S) (E P) fun ν => w.galoisIntegerLift 1 (Z ν)) →
          HasWeightedReductionApproximation w ω y (fun P => binomialConePoint w P n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    hControlledApprox ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z hZ
  choose y hyR hExistsApprox3 using hRatExists
  have hExistsE : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n (tau2 S) E fun ν => w.galoisIntegerLift 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.SubFamily := hIn hP
    have hPPowMulSPowLeQTwo : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := hPowLe P hP
    have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have hOneLeSPow2 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hPPowLeQTwo : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right hPPowNonneg hOneLeSPow2) hPPowMulSPowLeQTwo
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast hPPowLeQTwo
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.card_index_le_scale.trans hDLeS
    have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have hCardRatioLeTau : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ tau2 S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have hSLeInvPowMulPow : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd hPPowNonneg
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hSLeInvPowMulPow hPPowNonneg
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left hPPowMulSPowLeQTwo (by positivity)
    obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert hZ)
    exact ⟨E, by convert GoodPointAssembly.residueNear_mono w hE hCardRatioLeTau⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (hExistsE P hP).choose else fun _ _ => 0
  have hEZeroSpec : ∀ P ∈ ω.S, w.conjugatesNearResidues P n (tau2 S) (E₀ P) fun ν => w.galoisIntegerLift 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (hExistsE P hP).choose_spec
  have hNormYLe : ∀ v, norm2 (y v) ≤ ν + 3 * e + δ := fun v =>
    RenamingEquivariance.norm_le_of_integral_coordinates_close w hIn (hyR v) (hExistsApprox3 v E₀ hEZeroSpec) hδ1 (fun P hP => hν P hP _ _ (by convert (hEZeroSpec P hP).1))
  let matrixFamily : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := ShearChartMatrices.chartMatrix
  have hoff : ∀ v, matrixFamily v 0 0 * (τ • ϖ) + matrixFamily v 0 1 ≠ 0 := ShearChartMatrices.chartMatrix_affine_ne_zero (hAvoidSmall τ)
  have hCBound3 : Scatter.heightBoundAtShift w.toLocalExpansionData 3 3 diagonalEqualizer centralizerBound := by rw [hw]; exact hCBound
  have hHundredLeGCube : (100 : ℝ) ≤ G ^ 3 := le_trans hHundredLeG (le_self_pow₀ hOneLeG (by norm_num))
  have hRLeG : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) hSPowLeG)
  have hTRLeGSq : (t : ℝ) * R ≤ G * G := mul_le_mul hTLeG hRLeG (by linarith) (by linarith)
  have hNineLeGSq : 9 ≤ G * G := by nlinarith
  have hFourGSqLeGCube : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have hTBLeGSq : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left hGLarge2 t.2) (mul_le_mul_of_nonneg_right hTLeG (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have hGCubePowLeLambda : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hGPowLeLambda
  have hLogThreeLeGCube : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have hDLeGPow : w.supportedSet ≤ G ^ 3 := by linarith [le_self_pow₀ hOneLeG (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, hxSpec⟩ := RenamingEquivariance.dist_support_fiber_limit_le w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    hDLeGPow (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) matrixFamily ShearChartMatrices.det_chart_matrix ShearChartMatrices.chartMatrix_pairwise_cross_ne_zero ShearChartMatrices.house_chartMatrix_entry_le_three (by norm_num) hLogThreeLeGCube (τ • ϖ)
    (hHs τ) hoff hCentNonneg hCBound3 (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.smul4 (hyR v) t) (by positivity) hρ hBs hGCubePowLeLambda
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.smul4 hx t'
    refine Discretization.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set combinedBound := max C₁ (4 * centralizerBound + 1) + 8 with hSiteDef
      have hLeSquareSite : centralizerBound ≤ combinedBound := by linarith
      have hScaledLeSquareSite : 8 / 3 * centralizerBound ≤ combinedBound := by linarith
      have hErrorSqNonneg : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have hNormSmulY : ∀ v, norm2 (t • y v) = (t : ℝ) * norm2 (y v) := fun v => by
        have h1 := RenamingEquivariance.dist_smul_smul3 (y v) 0 t
        first
          | rw [MetricCone.smul_zero2] at h1
          | rw [_root_.smul_zero2] at h1
        exact h1
      have hScaledNormSqLe : ∀ v, (norm2 (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [hNormSmulY]
        have h0 : 0 ≤ norm2 (y v) := dist_nonneg
        have h1 := hNormYLe v
        have h2 : (t : ℝ) * norm2 (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * norm2 (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hSumScaledNormSqLe : ∑ v : Fin 3, (norm2 ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [hScaledNormSqLe 0, hScaledNormSqLe 1, hScaledNormSqLe 2]
      have hTwoLeTR : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul hTwoLeT hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have hLogShiftLe : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right hTwoLeTR (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have hLogShiftNonneg : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have hShiftMulLogLe : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) hLogShiftLe hLogShiftNonneg (by positivity)
      have hSumTBEq : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [hSumTBEq]
      have hA := mul_le_mul_of_nonneg_left hSumScaledNormSqLe hCentNonneg
      have hA' := mul_le_mul_of_nonneg_left hShiftMulLogLe hCentNonneg
      have hScaledTotalBound : (t' : ℝ) * (3 * (t * B) + centralizerBound * ∑ v : Fin 3, (norm2 ((fun v => t • y v) v) + 2) ^ 2 +
          centralizerBound * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + centralizerBound * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            centralizerBound * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + centralizerBound * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            centralizerBound * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + centralizerBound * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * centralizerBound * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + centralizerBound * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            centralizerBound * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (centralizerBound * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (centralizerBound * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have hTwoHRDivEq : 2 * h * R / c₀ = 2 * t * R := by rw [htDef]; ring
      rw [hTwoHRDivEq, ← htDef]
      have hLogTwoTRNonneg : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right hLeSquareSite (mul_nonneg t.2 hErrorSqNonneg)
      have hCoeffMulRLogLe := mul_le_mul_of_nonneg_right hScaledLeSquareSite (mul_nonneg (by linarith : (0 : ℝ) ≤ R) hLogTwoTRNonneg)
      beta_reduce at hScaledTotalBound
      have hfin : B + centralizerBound * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * centralizerBound * (R * Real.log (2 * t * R)) ≤
          B + combinedBound * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have hCoeffMulTSqLe : centralizerBound * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ combinedBound * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have hScaledCoeffMulRLogLe : 8 / 3 * centralizerBound * (R * Real.log (2 * (t : ℝ) * R)) ≤ combinedBound * (R * Real.log (2 * (t : ℝ) * R)) := hCoeffMulRLogLe
        linarith only [hCoeffMulTSqLe, hScaledCoeffMulRLogLe]
      exact (hScaledTotalBound.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => hExistsApprox3 v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have hHundredSLeH : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right hHundredLeS hS0.le
      linarith
    have hSevenTPrimeLeInvS : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [htPrimeDef2]
      have hcZeroMulSLe := mul_le_mul_of_nonneg_right hcZeroLeOne3 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have hInvGCubeLeInvSPow : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := hSPowLeG
        _ ≤ G ^ 3 := le_self_pow₀ hOneLeG (by norm_num)
    have hInvGCubeLeOne : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.weightSum3]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hxSpec (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, hQNonneg⟩, hQLower⟩, hQBound⟩
      beta_reduce
      have hP' : P ∈ w.SubFamily := hIn hP
      have hCPAtP := hCP P hP
      have hCentExprLeMax := le_max_right C₁ (4 * centralizerBound + 1)
      have hCOneLeMax := le_max_left C₁ (4 * centralizerBound + 1)
      have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have hSevenLePNat : 7 ≤ (P : ℕ) := by exact_mod_cast hSevenLeP
      have hCOneLeP : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : Uniform2 (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := hrAux P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, IsDecreasingProfile n (profile2 f h η β) := fun β => RenamingEquivariance.shifted_indicator_decreasing hJoin β
      have hc : ∀ β : Fin N × Fin k × Fin M, IsDecreasingProfile n (totalIndicatorProfile (n := k) f h η β.1) :=
        fun β => RenamingEquivariance.total_indicator_decreasing hJoin β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, profile2 f h η β j μ ≠ 0 →
          μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ hNonzero => RenamingEquivariance.mem_window_and_bounds_of_profile_ne_zero w.uniform_zilber_pink_of_reduction hJoin hP β j μ hNonzero
      have hSupportBounds2 : ∀ (β : Fin N × Fin k × Fin M) j μ, profile2 f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ hNonzero => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ hNonzero
          rw [haCoe] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => binomialConePoint w P n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), IsDecreasingProfile n (c₀ • profileMonomialTable (n := k) f h η r β i) :=
        fun β i => RenamingEquivariance.is_decreasing_profile_smul (RenamingEquivariance.linear_stage_weights_decreasing (hb β) (hc β) i) c₀
      have hBetaIndexSpec2 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          IsDecreasingProfile n ((a • linearStageWeights r (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i) :=
        fun β i => RenamingEquivariance.is_decreasing_profile_smul (RenamingEquivariance.linear_stage_weights_decreasing (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, binomialConePoint w P n (fun β i => (a • linearStageWeights r (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = binomialConePoint w P n (fun β i => t • (c₀ • profileMonomialTable (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (RenamingEquivariance.binomial_cone_point_smul w P hSevenLePNat n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← htMulCZero, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (algClosureZMod P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))
      have hnd : Function.Injective nd := ShearChartMatrices.nodeIndex_cast_injective (P : ℕ) (by omega)
      have hMappedLiftDotZero : ∀ v, w.ι P hP' (matrixFamily v 0 0) * (LocalModels.point2 (nd v)).1 + w.ι P hP' (matrixFamily v 0 1) * (LocalModels.point2 (nd v)).2 = 0 := by
        intro v
        simp [matrixFamily, ShearChartMatrices.chartMatrix, nd, LocalModels.point2, map_intCast]
      let s : OnePoint (algClosureZMod P) := ((((w.evalOrZero P n (τ • ϖ)).val : ℕ) : algClosureZMod P) : OnePoint (algClosureZMod P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, hvEq⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) = (((w.evalOrZero P n (τ • ϖ)).val : ℕ) : algClosureZMod P) :=
          OnePoint.coe_injective hvEq
        rw [← RenamingEquivariance.reduction_eq_cast_gather_val w hP' hn1] at h1
        have hvLt := v.isLt
        exact hC₁ w P hP' hCOneLeP τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have hModelCoordEq : (LocalModels.point2 s).1 = (LocalModels.point2 s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : LocalModels.point2 s = ((((w.evalOrZero P n (τ • ϖ)).val : ℕ) : algClosureZMod P), 1) := by simp [s, LocalModels.point2]
        rw [e1, RenamingEquivariance.reduction_eq_cast_gather_val w hP' hn1, one_mul]
      let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have hZNdEq : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have hEAux := RenamingEquivariance.three_node_limit_eq_tilted_cone w P hSevenLePNat hn1 hrp (E P) (by convert hU) haPos (fun β => profile2 f h η β)
        (fun β => totalIndicatorProfile (n := k) f h η β.1) hb hc (fun β j μ => RenamingEquivariance.shifted_indicator_zero_or_one f h η β j μ) hbs
        (fun β j μ => RenamingEquivariance.shifted_add_total_indicator_bound hJoin β j μ) z (fun v => (hZNdEq v).trans (hT' v).symm)
        (w.evalOrZero P n (τ • ϖ))
      have hH : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s = binomialConePoint w P n
          (fun β i => ((3 * a) • tiltedStageWeights r (a : ℝ) (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i)
          (fun _ => w.evalOrZero P n (τ • ϖ)) (E P) := hEAux
      have hBetaIndexSpec : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          IsDecreasingProfile n (((3 * a) • tiltedStageWeights r (a : ℝ) (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i) :=
        fun β i => RenamingEquivariance.is_decreasing_profile_smul (RenamingEquivariance.tilted_stage_weights_decreasing hhPos (hb β) (hc β) (hSupportBounds2 β) i) (3 * a)
      have hScaledEvalEq : binomialConePoint w P n (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i) (fun _ => w.evalOrZero P n (τ • ϖ)) (E P) =
          t' • binomialConePoint w P n (fun β i => ((3 * a) • tiltedStageWeights r (a : ℝ) (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i)
            (fun _ => w.evalOrZero P n (τ • ϖ)) (E P) := by
        rw [← RenamingEquivariance.binomial_cone_point_smul w P hSevenLePNat n
          (fun β i => ((3 * a) • tiltedStageWeights r (a : ℝ) (profile2 f h η β) (totalIndicatorProfile (n := k) f h η β.1)) i) hBetaIndexSpec t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← htPrimeMulThreeA, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).mean2 = 0 := fun v => by
        rw [hZNdEq v, ← hT' v]
        exact RenamingEquivariance.binomial_cone_first_moment_zero w P hSevenLePNat n _ hBetaIndexSpec2 _ (E P) (by convert hU)
      have hDistSmulEq : ∀ v, dist (w.reduce2 P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.reduce2 P (y v)) (T v) := fun v => by
        rw [hZNdEq v, w.reduction_smul3, RenamingEquivariance.dist_smul_smul3]
      have hQx := hQ hP' nd hnd hMappedLiftDotZero s hs hModelCoordEq z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, hDistSmulEq] at hQx
      have hD : dist (w.reduce2 P x) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left hQNonneg (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left hQLower (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left hQBound (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [hScaledEvalEq, w.reduction_smul3, RenamingEquivariance.dist_smul_smul3, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') hInvGCubeLeOne
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end ZetaTheory.GridApproximation
