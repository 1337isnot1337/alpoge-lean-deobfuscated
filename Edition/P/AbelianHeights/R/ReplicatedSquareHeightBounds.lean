/- Reading edition
Proves that the replicated square construction has heights of its points, group element
and coefficients bounded linearly in the normalized logarithmic height, given degree,
theta and parameter bounds.
-/

module

public import P.AbelianHeights.E.ExplicitArithmeticBoundFunctions
import P.AbelianHeights.H.HeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module HeightBounds11

private lemma assemble_normalized_height_bounds {c₀ boundSeq FP boundFn7 FS TranscendenceData : ℕ → ℕ}
    (hCurve7 : SmallIndexPrimitiveElementWith c₀ boundSeq) (hFP3 : LocalUnitScalingExistsWith FP)
    (hDegBound30 : PrimeIntegralBezoutWith boundFn7) (hFS2 : ConeCoordinateIntegralityWith FS)
    (hFactorData : DiscriminantExtensionBoundWith TranscendenceData) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.HasComplexityAtMost N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E remainder4 approxClosure auxConst5 logBound9 sizeConst4 CA C : ℝ} (hE : E = 2 * N + TranscendenceData N + 1)
    (hRemainderDef : remainder4 = |(boundSeq N : ℝ)| * (0 + 2 * E)) (hApproxDef : approxClosure = |(FP N : ℝ)| * (N * N + 2 * E))
    (hCoeffDef6 : auxConst5 = (1 + N) * approxClosure + N)
    (hExpBoundDef : logBound9 = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * auxConst5))
    (hCs : sizeConst4 = |(FP N : ℝ)| * (N * logBound9 + 2 * E))
    (hCA : CA = |(boundFn7 N : ℝ)| * (N * (sizeConst4 + logBound9) + 2 * E)) (hC : remainder4 + approxClosure + auxConst5 + sizeConst4 + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.GoodOutsidePrimes S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ liftData4 : AuxiliaryPointData 𝒞 L L', liftData4.isValidScaledChart g t y ∧ liftData4.hasLocalBoundsOn S (c₀ N) t y ∧
        logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C * (normalizedLogHeight3 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), liftData4.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1)) ∧
        logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), liftData4.A f] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) := by
  have hDegree := (hCurve7 N d hd).2
  have hD := hFactorData 𝒞 N d hsize hd
  have hLogS2 := hFS2 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, hThetaMulLower, hGenNotMem, hPhiDegreeLt, -, hSizeAux, -, hWBound, -, -⟩ := hsize
  have hThetaCoeff := hFP3 N d 𝒞.θ hd hThetaMulLower
  have hPhiCoeff := hFP3 N d 𝒞.Φ hd hPhiDegreeLt
  have hB := hDegBound30 N d g 𝒞.Φ hd hg hPhiDegreeLt
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hScaled : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have hC0Nonneg : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have hThetaCardLe : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast hThetaMulLower
  have hPhiCardLe : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast hPhiDegreeLt
  have hSumCardLe : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have hSumCardLeReal : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast hSumCardLe
  have hENonneg : 0 ≤ E := by rw [hE]; positivity
  have hRateNonneg : 0 ≤ remainder4 := by rw [hRemainderDef]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have hApproxNonneg : 0 ≤ approxClosure := by
    rw [hApproxDef]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hNNonneg hNNonneg) (by linarith))
  have hTailNonneg : 0 ≤ auxConst5 := by rw [hCoeffDef6]; exact add_nonneg (mul_nonneg (by linarith) hApproxNonneg) hNNonneg
  have hCastNonneg : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hConstNonneg : 0 ≤ logBound9 := by
    rw [hExpBoundDef]; exact add_nonneg hCastNonneg (mul_nonneg hNNonneg (mul_nonneg (by linarith) hTailNonneg))
  have hCoordNonneg : 0 ≤ sizeConst4 := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hNNonneg hConstNonneg) (by linarith))
  have hCANonneg : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg hNNonneg (add_nonneg hCoordNonneg hConstNonneg)) (by linarith))
  have hKLeE : (K : ℝ) + |(TranscendenceData N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have hC0LeE : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (TranscendenceData N) : (0 : ℝ) ≤ TranscendenceData N)]
  intro L L' _ _ _ _ _ t y D n S hGood hvalid _ hPoint hSp _ hSumAux
  obtain ⟨hFinrankLPrimeLe, hgen, hrel, -, hRelSpec, ⟨f₀, hf₀⟩, hdisc⟩ := hGood
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have hHeightRatioNonneg : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, normalizedLogHeight3 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at hPoint hSumAux hdisc ⊢
  have hLambdaGeOne : 1 ≤ Λ := by linarith
  have hLambdaNonneg : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have hRankL : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) hFinrankLPrimeLe
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hDegPosExt : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have hLogDiscL := log_abs_discr_nonneg47 L
  have hLogDiscExt := log_abs_discr_nonneg47 L'
  have hDiscLBound : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (TranscendenceData N : ℝ)]) hLambdaNonneg)
  have hPrimeLogSum2 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right hC0LeE hLambdaNonneg
    nlinarith
  have hDiscExtBound : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' hFinrankLPrimeLe t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold normalizedLogHeight3
      field_simp
    have hFinrankMul : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have hDegreeGeOne : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg hDegPos.le hLambdaNonneg
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hDegPos).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (TranscendenceData N : ℝ)) P
    have hMulLe := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (TranscendenceData N : ℝ)) P) hDegreeGeOne
    have hMulLeRight := mul_le_mul_of_nonneg_right hKLeE (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ hDegPosExt, hFinrankMul]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have hSumEq : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_primes_subtype S hSp
  have hMemPrimes : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have hSumNonneg : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, hThetaTop, -, hThetaSpec, hHeightBound⟩ := hDegree L hRankL S'
  obtain ⟨θ', hThetaPrime, -, hThetaPrimeSpec, hThetaPrimeBound⟩ := hDegree L' hFinrankLPrimeLe S'
  rw [hSumEq] at hHeightBound hThetaPrimeBound
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs hRelSpec) (congr_fun h a₀)
  obtain ⟨l, hLowerBound, hLintegral, hLocalL, hlh⟩ := hThetaCoeff L hRankL (fun a => D.s * t a) hu S'
  rw [hSumEq] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using hLintegral a
  set x := 𝒞.scaledCoordinates (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, aeval_scaled_eq_pow_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hLowerBound hDs)))
  obtain ⟨σ, hSigma, hPowerIntegral, hLocalSigma, hSigmaHalf⟩ := hPhiCoeff L' hFinrankLPrimeLe _ hWx S'
  rw [hSumEq] at hSigmaHalf
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [hSigma] using this
  obtain ⟨A, hASpec, hAint, hAAux⟩ := hB L' hFinrankLPrimeLe _ S' hω hPowerIntegral hLocalSigma
  rw [hSumEq] at hAAux
  have hLHeight : logHeight ![(1 : L), l] / finrank ℚ L ≤ approxClosure * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← logHeight_algebraMap_div_finrank (L' := L')]
      exact hPoint (Sum.inl a)
    have hX := sum_div_le_card_mul hb
    have hThetaCardMul : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul hThetaCardLe hScaled hC0Nonneg hNNonneg
      have := mul_le_mul_of_nonneg_right h1 hLambdaNonneg
      linarith
    have h := div_le_abs_mul_sum hDegPos (Finset.sum_nonneg fun a _ => logHeight_nonneg _) hLogDiscL
      hSumNonneg hlh (a := N * N) (hX.trans hThetaCardMul) hDiscLBound hPrimeLogSum2
    rw [hApproxDef]
    exact h
  have hLHeightExt : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ approxClosure * Λ := by
    rw [logHeight_algebraMap_div_finrank]
    exact hLHeight
  have hXHeight : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ auxConst5 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.lossWeight v * D.trivialAbelianVariety t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.scaledCoordinates, AuxiliaryPointData.trivialAbelianVariety, Cone.lossWeight, mul_pow, mul_assoc]
    have hw : (𝒞.lossWeight v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.lossWeight, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.lossWeight, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (hSizeAux j)
        linarith
    have h1 := logHeight_mul_le4 (algebraMap L L' l ^ 𝒞.lossWeight v) (D.trivialAbelianVariety t y v)
    rw [logHeight_pow4] at h1
    have h2 := (div_le_iff₀ hDegPosExt).mp (hPoint v)
    have hMulDiv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hDegPosExt).mp hLHeightExt)
      (Nat.cast_nonneg (𝒞.lossWeight v))
    have hMulRate := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg hApproxNonneg hLambdaNonneg) hDegPosExt.le)
    have hScaledMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaled hLambdaNonneg) hDegPosExt.le
    rw [e, div_le_iff₀ hDegPosExt, hCoeffDef6]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ logBound9 * Λ := fun f => by
    have h := log_height_aeval_le (𝒞.W f) L' x
    have hBf := log_coeff_sum_le_of_bounded (𝒞.W f) N (hWBound f).1 (hWBound f).2 hSumCardLe
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (auxConst5 * Λ) * finrank ℚ L' := by
      have := sum_div_le_card_mul (d := (finrank ℚ L' : ℝ)) hXHeight
      rwa [div_le_iff₀ hDegPosExt] at this
    have hs' := mul_le_mul_of_nonneg_right hSumCardLeReal (mul_nonneg (mul_nonneg hTailNonneg hLambdaNonneg) hDegPosExt.le)
    have hWDegree : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (hWBound f).1
    have hDegHeightSum : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (auxConst5 * Λ * finrank ℚ L')) :=
      mul_le_mul hWDegree (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) hNNonneg
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right hCastNonneg hLambdaGeOne)) hDegPosExt.le
    rw [div_le_iff₀ hDegPosExt, hExpBoundDef]
    linarith
  have hSigmaHeight : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ sizeConst4 * Λ := by
    have hX := sum_div_le_card_mul hW
    have hCardMul3 : (Fintype.card 𝒞.Φ : ℝ) * (logBound9 * Λ) ≤ N * logBound9 * Λ := by
      have := mul_le_mul_of_nonneg_right hPhiCardLe (mul_nonneg hConstNonneg hLambdaNonneg)
      linarith
    have h := div_le_abs_mul_sum hDegPosExt (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogDiscExt
      hSumNonneg hSigmaHalf (a := N * logBound9) (hX.trans hCardMul3) hDiscExtBound hPrimeLogSum2
    rw [hCs]
    exact h
  have hProdHeight : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (sizeConst4 + logBound9) * Λ := fun f => by
    have h1 := logHeight_mul_le4 σ (aeval x (𝒞.W f))
    have h2 := hSigmaHeight
    have h3 := hW f
    rw [div_le_iff₀ hDegPosExt] at h2 h3 ⊢
    linarith
  have hAHeight : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sum_div_le_card_mul hProdHeight
    have hCardMul3 : (Fintype.card 𝒞.Φ : ℝ) * ((sizeConst4 + logBound9) * Λ) ≤ N * (sizeConst4 + logBound9) * Λ := by
      have := mul_le_mul_of_nonneg_right hPhiCardLe (mul_nonneg (add_nonneg hCoordNonneg hConstNonneg) hLambdaNonneg)
      linarith
    have h := div_le_abs_mul_sum hDegPosExt (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogDiscExt
      hSumNonneg (hAAux f) (a := N * (sizeConst4 + logBound9)) (hX.trans hCardMul3) hDiscExtBound hPrimeLogSum2
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ remainder4 + approxClosure + auxConst5 + sizeConst4 + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) hLambdaNonneg
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨hThetaPrime, hThetaTop, mul_ne_zero hLowerBound hDs, inv_ne_zero hSigma, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => hThetaSpec _ (hMemPrimes q hq)⟩, ⟨θ', rfl, fun q hq => hThetaPrimeSpec _ (hMemPrimes q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hASpec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuation_le_one_of_isIntegral6 w ((hsS a).algebraMap), ?_⟩
    exact exists_unit_coord_of_mem_prime (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (hLocalL _ (hMemPrimes q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuation_le_one_of_isIntegral6 w ((hLogS2 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (hMemPrimes q hq) w hw
  · intro w hw
    have hOmegaEq : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : AuxiliaryPointData 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, AuxiliaryPointData.omega, AuxiliaryPointData.trivialAbelianVariety, div_inv_eq_mul, mul_comm]
    simp only [hOmegaEq]
    exact ⟨fun f => valuation_le_one_of_isIntegral6 w (hPowerIntegral f), hLocalSigma _ (hMemPrimes q hq) w hw⟩
  · have h := div_le_abs_mul_sum hDegPosExt le_rfl hLogDiscExt hSumNonneg (X := 0) (C := boundSeq N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (boundSeq N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hThetaPrimeBound)
      (by simp) hDiscExtBound hPrimeLogSum2
    rw [← hRemainderDef] at h
    exact h.trans (hle (by linarith))
  · have h := div_le_abs_mul_sum hDegPos le_rfl hLogDiscL hSumNonneg (X := 0) (C := boundSeq N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (boundSeq N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hHeightBound)
      (by simp) hDiscLBound hPrimeLogSum2
    rw [← hRemainderDef] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact hLHeight.trans (hle (by linarith))
  · exact fun v => (hXHeight v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [logHeight_inv2]
    exact hSigmaHeight.trans (hle (by linarith))
  · exact fun f => (hAHeight f).trans (hle (by linarith))
theorem replicated_square_height_bounds : liftBoundHolds := by
  intro c₀ boundSeq FP boundFn7 FS TranscendenceData hCurve7 hFP3 hDegBound30 hFS2 hFactorData 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have hFPAbs : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have hAbsCast : |(boundFn7 N : ℝ)| = boundFn7 N := abs_of_nonneg (Nat.cast_nonneg _)
  have hFieldAbs : |(boundSeq N : ℝ)| = boundSeq N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(hCurve7 N d hd).1, assemble_normalized_height_bounds hCurve7 hFP3 hDegBound30 hFS2 hFactorData a₀ α hsize hg hd
    hK hC₀ (E := rankShift N (TranscendenceData N)) (approxClosure := primeScaledBound N (FP N) (TranscendenceData N))
    (auxConst5 := firstLiftBound N (FP N) (TranscendenceData N)) (logBound9 := secondLiftBound N (FP N) (TranscendenceData N))
    (sizeConst4 := thirdLiftBound N (FP N) (TranscendenceData N))
    (CA := baseLiftBound N (FP N) (boundFn7 N) (TranscendenceData N))
    (by unfold rankShift; push_cast; ring) rfl
    (by rw [hFPAbs]; unfold primeScaledBound; push_cast; ring)
    (by unfold firstLiftBound; push_cast; ring)
    (by unfold secondLiftBound; push_cast; ring)
    (by rw [hFPAbs]; unfold thirdLiftBound; push_cast; ring)
    (by rw [hAbsCast]; unfold baseLiftBound; push_cast; ring)
    (le_of_eq (by rw [hFieldAbs]; unfold totalLiftBound; push_cast; ring))⟩

end ArithmeticCore.AbelianHeights2
