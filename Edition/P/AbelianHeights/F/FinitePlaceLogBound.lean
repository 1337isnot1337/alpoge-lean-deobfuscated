/- Reading edition
Combines valuation, normalization, logarithmic-derivative, and scaling inputs to give
lower bounds on logarithmic norm sets at finite places for scaled theta forms.
-/

module
public import P.AbelianHeights.P.PlaceOrderValuationLemmas
public import P.AbelianHeights.D.DifferentialFormIntegrality

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential DifferentialFormIntegrality

private theorem finite_place_bound_aux (hSubringExists2 : gaussValuationExists) (hStepInput2 : projectiveCoordNormalization)
    (hLog : dlogDenominatorBound) (hRestrict6 : LogNormBoundDescendsInTower) (hFormTransfer : formInScalarMultiple)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : ThetaCharacteristic g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (hRhoNe6 : ρ (X (zeroCharacteristic hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : refFormScaledIntegral hM ρ y m₀ N₁) (hBoundedRatios : boundedDegreeRatios hM ρ δ)
    (hFormProp : ImportedTopFormModel.tripleForm m = algebraMap L (thetaFunctionField hM ρ) a • ImportedTopFormModel.tripleForm m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (thetaFunctionField hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (thetaFunctionField hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (thetaFunctionField hM ρ) K')) = ⊤)
    (hw' : IsAbovePlace2 w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.logNormSet2 w w' O).Nonempty ∧ ∀ t ∈ m.logNormSet2 w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : ThetaCharacteristic g M → K' := fun c =>
    algebraMap (thetaFunctionField hM ρ) K' (thetaRatio2 hM ρ c) with hrDef
  have hAdjoinTop13 : IntermediateField.adjoin L' (Set.range r) = ⊤ := adjoin_ratios_compositum_eq_top hM ρ htop
  have hr0 : r (zeroCharacteristic hM) = 1 := by
    simp only [hrDef, base_ratio_eq_one hM ρ hRhoNe6, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (thetaFunctionField hM ρ) K' (m.coord j : thetaFunctionField hM ρ) :=
    isTranscendenceBasis_base_change (fun j => (m.coord j : thetaFunctionField hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', aCompAdd, hEmbed3, hAdjoin2, hAdjoinTop, hx0, hu, hRank⟩ :=
    hStepInput2 L' K' g (ThetaCharacteristic g M) r (zeroCharacteristic hM) _ w' hAdjoinTop13 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (thetaFunctionField hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (thetaFunctionField hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (thetaFunctionField hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (thetaFunctionField hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (thetaFunctionField hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (thetaFunctionField hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : IsAbovePlace2 w w'' := is_above_place_trans hw' hEmbed3
  set u : Fin g → K'' := fun j => linearThetaCombination hM ρ (aCompAdd j.succ) / linearThetaCombination hM ρ (aCompAdd 0)
    with huDef
  have hu' : AlgebraicIndependent L'' u := hu
  have hX0Ne : linearThetaCombination hM ρ (aCompAdd 0) ≠ (0 : K'') := hx0
  have hAdjoinTopPrime : IntermediateField.adjoin L''
      (Set.range (algebraMap (thetaFunctionField hM ρ) K'')) = ⊤ :=
    adjoin_tower_eq_top (L' := L') (K := thetaFunctionField hM ρ) (K' := K') htop hAdjoin2
  obtain ⟨hfd, hrank⟩ := hBoundedRatios L'' K'' aCompAdd hAdjoinTopPrime hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨subringO, hSubringInt, hSubring2, hValuationSpec2⟩ := hSubringExists2 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, hlProp⟩ := exists_prime_valuation_lt_one w
  have hValLtOne : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 hlProp
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨hValLe5, hValEq13⟩ := hValuationSpec2 (l : L'') hlq hValLtOne
  have hLogBound := hLog L'' K'' g δ l u w'' (l : L'') subringO hl hValLtOne hu' hfd hrank hSubringInt hSubring2 hlq hValLtOne
    hValLe5 hValEq13
  obtain ⟨baseIndex, hyb, hsup, hYMax⟩ := exists_max_coord_at_place w y hy
  obtain ⟨B, hB⟩ := exists_kaehler_basis_of_trdeg (k := L'') u hu' halg
  have hWedgeEq : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, hGamma8⟩ : ∃ γ : K'', γ =
      algebraMap (thetaFunctionField hM ρ) K'' (m₀.coeff : thetaFunctionField hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (thetaFunctionField hM ρ) K''
          (m₀.coord j : thetaFunctionField hM ρ))) := ⟨_, rfl⟩
  have hM0Eq : m₀.formIn2 L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [ImportedTopFormModel.formIn2, iotaMulti_eq_det_smul B, smul_smul, hGamma8]
  have hγ : γ ≠ 0 := by
    rw [hGamma8]
    refine mul_ne_zero ?_ (det_ne_zero_of_span_eq_top B _ (span_differentials_eq_top _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (thetaFunctionField hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact isAlgebraic_compositum (fun j => (m₀.coord j : thetaFunctionField hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field hAdjoinTopPrime
  have hM0Ne : m₀.formIn2 L'' K'' ≠ 0 := by
    rw [hM0Eq]
    exact smul_ne_zero hγ (exterior_power_basis_ne_zero B)
  obtain ⟨Y, hYDef⟩ : ∃ Y : K'', Y = algebraMap L K'' (y baseIndex ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [hYDef]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, hBeta7⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y baseIndex ^ 2) • m₀.formIn2 L'' K'') := by
    rw [hWedgeEq, hM0Eq, ← hYDef, smul_smul, smul_smul, hBeta7, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' baseIndex aCompAdd β hyb hX0Ne hM0Ne hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ subringO :=
    fun e he => (hSubring2 e).2 he
  have hUMem : ∀ j, u j ∈ subringO := by
    intro j
    have h := (hSubringInt (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have hScaledMem : (N₁ : K'') * β ∈ subringO := by
    refine mem_of_isIntegral_adjoin2 subringO _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨idx29, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (hAdjoinTop _ _)
    · show algebraMap L K'' (y c / y baseIndex) ∈ subringO
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((valuation_algebra_map_le_one_iff hw'' _).2 (hYMax c))
    · refine mem_of_isIntegral_adjoin2 subringO _ ?_ _ (hRank c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact hUMem j
  have hHeightBound := hFormTransfer g L (thetaFunctionField hM ρ) m m₀ a L'' K'' hFormProp
  have hLogBound26 : ∀ t ∈ m.logNormSet2 w w'' subringO,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, hcProp, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := scaled_form_mem_valuationSubring subringO u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      hHeightBound (hYDef ▸ hβ) hScaledMem hLogBound hC hY hcProp
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y baseIndex ^ 2))) ≤ 1 := by
      refine (hSubring2 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, hYDef,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (prime_pow_dvd_factorial_pow g δ l hl)
    exact log_abs_bound_of_integral_quotient hw'' a (y baseIndex) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨hNormInt, hHeight10⟩ := hRestrict6 g L (thetaFunctionField hM ρ) m w _ L' L'' K' K'' w' w'' subringO
    hEmbed3 hSubring2 hLogBound26
  have hNormPos := absNorm_ne_zero_and_valuation_lt_one w
  have hNormNe : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact hNormPos.1
  have hNormValLt : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 hNormPos.2
  obtain ⟨hNormMem, -⟩ := hValuationSpec2 _ hNormNe hNormValLt
  have hClearDenom : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ subringO.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := hNormMem (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ subringO
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨subringO.comap (algebraMap K' K''), hNormInt, hClearDenom, ?_, hHeight10⟩
  have hCoordNe : ∀ j, algebraMap (thetaFunctionField hM ρ) K' (m.coord j : thetaFunctionField hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set coordUnits : Fin g → K'ˣ := fun j => Units.mk0 _ (hCoordNe j)
  obtain ⟨k, hk⟩ := hClearDenom (algebraMap (thetaFunctionField hM ρ) K' (m.coeff : thetaFunctionField hM ρ) *
    ∏ j, (coordUnits j : K'))
  have hNormNe3 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact hNormPos.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero hNormNe3),
    ⟨1, fun _ => _, fun _ => coordUnits, fun _ => hk, ?_⟩, rfl⟩
  rw [ImportedTopFormModel.formIn2, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (thetaFunctionField hM ρ) K'
      (m.coord j : thetaFunctionField hM ρ))) = fun j => D L' K' ((coordUnits j : K'ˣ) : K') from rfl,
    smul_iotaMulti_logDeriv]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ hNormNe3, one_pow, map_one, one_mul]

theorem finite_place_bound_of_inputs : finitePlaceBoundOfInputs := by
  intro hSubringExists2 hStepInput2 hLog hRestrict6 hFormTransfer g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hRhoNe6 hy ha hN₁ hInt
    hBoundedRatios hFormProp w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact finite_place_bound_aux hSubringExists2 hStepInput2 hLog hRestrict6 hFormTransfer g M hM L y F ρ m m₀ a N₁ δ hN₁ hRhoNe6
    hy ha hInt hBoundedRatios hFormProp w L' K' w' hinj htop hw'

end ArithmeticCore.AbelianHeights2
