/- Reading edition
States that for large parameters and nondegenerate inputs, the Gram pairing between the
summed and joint outputs is at most the entropy budget plus I·x⁻⁹.
-/

module

public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.O.OutputMomentsAndNormBounds
public import P.Zeta.C.CoverGramLogBound
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.P.PrimeLyingOverExistence
public import P.Zeta.D.DistinguishedPrimeErrorBound
public import P.Zeta.F.FlattenedStepFunctionBounds
public import P.Zeta.R.ReciprocalProductErrorBound
public import P.ZeroEstimates.P.PartitionNormAndGramCompare

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem RefinedSetup.uniform_bound_of_band_approximant (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      pairing2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) ≤ R.entropyBudget2 + Support2.I * Support2.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := RefinedSetup.outputs_firstMoment_zero_and_norm_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨cL, hL⟩ := ZeroDensityData2.cover_gram_le_log_bound (L := L) hH 4 1
  obtain ⟨xB, hB⟩ := DistinguishedPrimeBounds.eventually_distinguished_prime_error_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max cL 8), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  have hcF : cF ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcNLe : cN ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcLLe : cL ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hEightLeBound : 8 ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨xThreshold, hxF⟩ := hF bound5 hcF windowProfileFamily2 upperExponent c B
  obtain ⟨xN, hxN⟩ := hN bound5 hcNLe windowProfileFamily2 upperExponent c B
  refine ⟨max (max xThreshold xN) (max xB (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun Support2 R hx X blockPoints hXSpec => ?_⟩
  have hThresholdFLeX : xThreshold ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxNLeX : xN ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxBLeX : xB ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hGalCardLeX : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ Support2.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hOneLeAutCard : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have hHundredLeX : 100 ≤ Support2.x := by nlinarith
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  haveI := Support2.qNeZero
  obtain ⟨family, primeSet, hFamilySpec2, hAdmissible, hFamilyCondition, hFamilyAux7, hPrimeBounds, -, hContextSpec, hqAux, hCardBound, hSizeEstimate⟩ := hxF Support2 R hThresholdFLeX
  obtain ⟨-, -, -, -, -, hNResult⟩ := hxN Support2 R hxNLeX X blockPoints hXSpec
  have hX1 := hB windowProfileFamily2 bound5 upperExponent c B Support2 R hxBLeX
  have hNotDvdDiscr : Good L ⟨R.q₀, R.hqZeroPrime⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have hDiscrNeZero : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hDiscrNeZero) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.hDiscrLe
    have h3 := R.hKZeroLtQZero
    omega
  obtain ⟨p₀, hp₀⟩ := PrimesAbove2.exists_prime_over_of_growth ⟨R.q₀, R.hqZeroPrime⟩ hNotDvdDiscr
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.hKZeroLtQZero,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with hPEq9
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : ZeroDensityData2 L := R.L' p with hE
  have hEBound : E.withinBounds bound5 := R.hPlanWithinBounds p₀ hmem
  have hEPEqQ0 : E.P = R.q₀ := hP
  set f : R.ComponentIndex2 → ZeroDensityData2.DepthProfile L := fun k => E.flat Support2.a₀ (R.S k) with hfDef
  have hFiberSum : ∀ (b : Fin Support2.I) τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      R.S k.1 (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ (Support2.exponentBound : ℝ) / 2 := by
    intro b τ u
    have := primeSet p b τ u
    simpa only [FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b] using this
  have hFiberSum2 : ∀ (b : Fin Support2.I) τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      R.S k.1 (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ Support2.sc.n := by
    intro b τ u
    have := hFamilySpec2 p hPp b τ u
    simpa only [FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b] using this
  have hHalfParamNonneg : (0 : ℝ) ≤ Support2.exponentBound / 2 := by positivity
  have hFUpper : ∀ k τ j, f k τ j ≤ Support2.exponentBound := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ Support2.exponentBound / 2 :=
      FlattenedStepBounds.flat_le_of_shifted_sum_le (family p (R.pieceBlock k)) hHalfParamNonneg (hFiberSum (R.pieceBlock k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ Support2.exponentBound := by linarith [show (0 : ℝ) ≤ Support2.exponentBound from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.pieceBlock k = R.pieceBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' hkNe hb τ j h0 => FlattenedStepBounds.flat_eq_zero_of_disjoint_support (family p (R.pieceBlock k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => hkNe (congrArg Subtype.val h)) τ j h0
  have hFiberSumLe : ∀ b V, E.classMass (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.pieceBlock k₁ = b), f k₁ τ j) V ≤
      Support2.sc.n := by
    intro b V
    have h := FlattenedStepBounds.aggregate_sum_flat_le (family p b) (hFiberSum2 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.pieceBlock k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, E.flat Support2.a₀ (R.S k.1) τ j) := by
      funext τ j; exact FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.ha0_2
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith [R.hundred_le]
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hXPowLeZ : Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hOneLeQ
    have h3 : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.hZLower]
  have hXPowHundredTwentyLeZ : Support2.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ hXPowLeZ
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hxPowFourLeZ : Support2.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans hXPowHundredTwentyLeZ
  have hZLeZPowFour : R.Z ≤ R.Z ^ 4 := le_self_pow₀ hOneLeZ (by norm_num)
  have hILeZ : (Support2.I : ℝ) ≤ R.Z := by
    refine Support2.index_le_pow.trans (le_trans ?_ hXPowLeZ)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hLogXPos : 0 < Real.log Support2.x := Real.log_pos (by linarith)
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hOneLeCeil : 1 ≤ Support2.exponentBound := by
    unfold ZeroDensityData.exponentBound; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hCeilLeZ : (Support2.exponentBound : ℝ) ≤ R.Z := by
    have h1 : (Support2.exponentBound : ℝ) < Support2.x * Real.log Support2.x ^ 2 + 1 := by
      unfold ZeroDensityData.exponentBound; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x * Support2.x ^ 2 := by gcongr
    have h3 : Support2.x * Support2.x ^ 2 + 1 ≤ Support2.x ^ 4 := by nlinarith
    linarith
  have hHundredLeQ : (100 : ℝ) ≤ R.q₀ := by
    have h1 : Support2.x ≤ Support2.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one Support2.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.hqZeroLower]
  have hτ : R.sc'.τ ≤ 1 := ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.tau_le_one R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card Support2.w.D := by rw [← ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.card_aut_eq_card_index Support2.w]; exact hOneLeAutCard
  have hQPos : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have hqPrimeLeQ : (R.q' : ℝ) ≤ Support2.q := by
    have hqNonneg : (0 : ℝ) ≤ Support2.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card Support2.w.D * R.q' := le_mul_of_one_le_left hQPos.le hD1
    have h2 : R.sc'.τ * Support2.q ≤ 1 * Support2.q := mul_le_mul_of_nonneg_right hτ hqNonneg
    linarith [hqAux]
  have hCardFinILe : (Fintype.card (Fin Support2.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact hILeZ.trans hZLeZPowFour
  have hCardSectorLe : (Fintype.card R.ComponentIndex2 : ℝ) ≤ E.Z ^ 4 := hCardBound.trans hZLeZPowFour
  have hSizeSectorLe : E.entropyBudget R.ComponentIndex2 Support2.q ≤ E.Z ^ 4 := hSizeEstimate.trans hZLeZPowFour
  have hSizeFinILe : E.entropyBudget (Fin Support2.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin Support2.I) : ℝ) * Fintype.card Support2.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.card_aut_eq_card_index Support2.w]
    have hl : Real.log R.q' ≤ 2 * Support2.x ^ 2 := (Real.log_le_log hQPos hqPrimeLeQ).trans Support2.log_two_mul_cube_le
    have hLogQPrimeNonneg : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ Support2.x := by nlinarith
    have hTwoXCubeLeZ : 2 * Support2.x ^ 3 ≤ R.Z := by nlinarith
    calc (Support2.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * Support2.x * (2 * Support2.x ^ 2) := by gcongr
      _ = R.Z * (2 * Support2.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left hTwoXCubeLeZ (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ hOneLeZ (by norm_num)
  have hqUpsLeTop : Support2.q * E.Υ ≤ E.top := by
    have h1 : (Support2.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (hPrimeBounds p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [hEPEqQ0]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((Support2.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have hECond : E.HasPairedSetup 4 R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints :=
    ⟨hOneLeCeil, hCeilLeZ, hXSpec, hCardFinILe, hCardSectorLe, hSizeSectorLe, hSizeFinILe, hFamilyCondition, hFamilyAux7, hqAux, hqUpsLeTop, (hPrimeBounds p).2.2.1⟩
  have hEContext : E.AdmissibleModulus Support2.exponentBound Support2.sc.n R.q' := hContextSpec p hPp
  have hnx : (Support2.sc.n : ℝ) ≤ 2 * Support2.x ^ 2 := by
    have h1 : R.q₀ ^ Support2.sc.n ≤ R.q' := by
      have := hEContext.2.1
      rw [hEPEqQ0] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have hq0PowLeQPrime : ((R.q₀ ^ Support2.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at hq0PowLeQPrime
    have h2 : (R.q₀ : ℝ) ^ Support2.sc.n ≤ Support2.q := hq0PowLeQPrime.trans hqPrimeLeQ
    have hOneLeLogQ0 : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans hHundredLeQ)
    have h3 : (Support2.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log Support2.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [hHundredLeQ]) _) h2
    have h4 : (Support2.sc.n : ℝ) ≤ Support2.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeLogQ0
    linarith only [h3, h4, Support2.log_two_mul_cube_le]
  have hnLeZCube : (Support2.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * Support2.x ^ 2 ≤ R.Z := by
      have hTwoLeXSq : (2 : ℝ) ≤ Support2.x ^ 2 := by nlinarith only [hHundredLeX]
      calc 2 * Support2.x ^ 2 ≤ Support2.x ^ 2 * Support2.x ^ 2 := mul_le_mul_of_nonneg_right hTwoLeXSq (sq_nonneg _)
        _ = Support2.x ^ 4 := by ring
        _ ≤ R.Z := hxPowFourLeZ
    have hZLeCube : R.Z ≤ R.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
    show (Support2.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ Support2.sc.n := by
    show Q ^ R.r' * R.q₀ ^ Support2.sc.n = Q ^ R.r' * E.P ^ Support2.sc.n
    rw [hEPEqQ0]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [hEPEqQ0]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.hQPrime R.hqZeroPrime).2
      (by have := R.hQK0; have := R.hKZeroLtQZero; omega))
  have hLApply := hL E (hEBound.mono hcLLe) R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints hECond f hFUpper hdisj Support2.sc.n (Q ^ R.r')
    hFiberSumLe hnLeZCube hEContext hq' hcop
  have hZPos : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.depth6 := le_trans hEightLeBound hEBound.1
  have hU : Uniform2 (fun o (k : R.ComponentIndex2) => X k o) :=
    Locality.nondegenerate_fst_of_pair (E := fun o (k : R.ComponentIndex2) => X k o) (E' := fun o (b : Fin Support2.I) => blockPoints b o) hXSpec
  have hXNondegenerate : ∀ k, Uniform2 (X k) := fun k => (nondegenerate_family_iff.mp hU).1 k
  have hWeightLevelSpec : ∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (E.weightLevelSet (f k)) := fun k =>
    ⟨(hAdmissible k).1, (hAdmissible k).2.1, E.g, E.width_params_exist, E.hAdmit, ZeroDensityData2.SliceDecomposition.hMapLevels E (fun τ j => hFUpper k τ j)⟩
  set sectorGather : R.ComponentIndex2 → Support2.w.W.M.F := fun k => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k) with hMemGraph
  set levelGather : R.ComponentIndex2 → Support2.w.W.M.F := fun k => R.ℛ.evalOrZero (E.weightLevelSet (f k)) Support2.q (X k) with hyc
  have hGatherEqBoxSum : R.gatheredBoxSum X = coneSum Finset.univ sectorGather := rfl
  have hDistSqEqSum : dist (R.gatheredBoxSum X) (coneSum Finset.univ levelGather) ^ 2 = ∑ k, dist (sectorGather k) (levelGather k) ^ 2 := by
    rw [hGatherEqBoxSum]
    exact RealizationSystem.dist_sq_finset_box_sum_of_flat (w := Support2.w) hU sectorGather levelGather
      (fun k => R.ℛ.outputNode (X k) (hAdmissible k) hFamilyCondition (hXNondegenerate k)) (fun k => R.ℛ.outputNode (X k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k))
      (fun k => R.ℛ.fix (X k) (hAdmissible k) hFamilyCondition (hXNondegenerate k)) (fun k => R.ℛ.fix (X k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k))
  have hk : ∀ k, dist (sectorGather k) (levelGather k) ^ 2 ≤
      energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.reduction_dist_sq_le_step_error_sum (by omega) (by omega) (hAdmissible k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k)
  have hFiberSumBound2 : ∀ b : Fin Support2.I, ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k.1)) (E.weightLevelSet (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (ZeroDensityData2.sum_energy_distance_le (family p b) Support2.exponentBound) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have hTotalSumBound : ∑ k, energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) ≤
      Support2.I * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.pieceBlock (fun k => energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)))]
    calc _ ≤ ∑ _b : Fin Support2.I, (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => hFiberSumBound2 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hOneLeT : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.hundred_le_T
  have hTPos : 0 < R.sc'.T := by linarith
  have hETSqLeInvZSq : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hTEightLeTPow : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.depth6 := pow_le_pow_right₀ hOneLeT hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ hOneLeZ hEightLeBound) hEBound.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hTPos 8) hTEightLeTPow)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hTPos.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos hZPos 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos hZPos 2) (pow_le_pow_right₀ hOneLeZ (by norm_num))
  have hCardMulETSqLeInvZ : (Fintype.card R.ComponentIndex2 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.ComponentIndex2 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul hCardBound hETSqLeInvZSq (mul_nonneg R.sc'.tPowInvPos.le (sq_nonneg _)) hZPos.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hZPos.ne', one_mul]
  have hXNegTwentySeven : Support2.x ^ (-27 : ℝ) = (Support2.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hNInvPowBound : (Support2.sc.n : ℝ) * (Support2.x ^ 27)⁻¹ ≤ 2 * (Support2.x ^ 25)⁻¹ := by
    have hx2 : Support2.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have hxPowInvNonneg : (0 : ℝ) ≤ (Support2.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show Support2.x ^ 27 = Support2.x ^ 25 * Support2.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (Support2.sc.n : ℝ) * (Support2.x ^ 25)⁻¹ * (Support2.x ^ 2)⁻¹ ≤ 2 * Support2.x ^ 2 * (Support2.x ^ 25)⁻¹ * (Support2.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx hxPowInvNonneg) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (Support2.x ^ 25)⁻¹ * (Support2.x ^ 2 * (Support2.x ^ 2)⁻¹) := by ring
      _ = 2 * (Support2.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.gatheredBoxSum X) (coneSum Finset.univ levelGather) ^ 2 ≤
      16 * Support2.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Support2.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [hDistSqEqSum]
    have hs1 : ∑ k, dist (sectorGather k) (levelGather k) ^ 2 ≤ ∑ k, energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) +
        Fintype.card R.ComponentIndex2 * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ Support2.I := Nat.cast_nonneg _
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have hScaledErrorBound : (Support2.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ))) ≤
        16 * Support2.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Support2.x ^ 25)⁻¹ := by
      rw [hXNegTwentySeven]
      have hCoeffNonneg : (0 : ℝ) ≤ 8 * Support2.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (Support2.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * (Support2.x ^ 27)⁻¹)) =
            8 * Support2.I * Fintype.card (L ≃ₐ[ℚ] L) * ((Support2.sc.n : ℝ) * (Support2.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * Support2.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (Support2.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left hNInvPowBound hCoeffNonneg
        _ = _ := by ring
    linarith
  have hGramEstimate3 : pairing2 (coneSum Finset.univ levelGather ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) ≤ R.entropyBudget2 + (R.Z ^ 1)⁻¹ := hLApply
  have hlip : pairing2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) - pairing2 (coneSum Finset.univ levelGather ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) ≤
      norm2 (R.jointCoordinatePartition X blockPoints) * dist (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (coneSum Finset.univ levelGather ⊞₂ R.coordinatePartition X blockPoints) := by
    rw [MetricCone.inner_comm (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints), MetricCone.inner_comm (coneSum Finset.univ levelGather ⊞₂ R.coordinatePartition X blockPoints)]
    exact MetricCone.inner_sub_le_norm_mul_dist _ _ _
  have hdb : dist (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (coneSum Finset.univ levelGather ⊞₂ R.coordinatePartition X blockPoints) ≤
      dist (R.gatheredBoxSum X) (coneSum Finset.univ levelGather) := by
    have h := MetricCone.dist_box_eq_of_compatible (R.gatheredBoxSum X) (R.coordinatePartition X blockPoints) (coneSum Finset.univ levelGather) (R.coordinatePartition X blockPoints)
    rwa [dist_self, add_zero] at h
  have hNormNonneg : 0 ≤ norm2 (R.jointCoordinatePartition X blockPoints) := dist_nonneg
  have hfin := ReciprocalProductBound.quantitative_error_bound hGalCardLeX hOneLeAutCard (by exact_mod_cast R.I_pos) hXPowHundredTwentyLeZ hNResult hNormNonneg dist_nonneg hS2
  have hZPowOneInvLe : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have hxRpowNegNine : Support2.x ^ (-9 : ℝ) = (Support2.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb hNormNonneg
  rw [hxRpowNegNine]
  linarith

end ZetaTheory
