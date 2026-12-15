/- Reading edition
Proves the box condition for fixed-site profiles built from bounded nonnegative step data,
and that scaled weights stay below a threshold when all scaled entries do.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedBandProfiles
public import P.Zeta.F.FlattenedStepFunctionBounds
public import P.Zeta.I.IndexedProfilePairingBound
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.G.GatheredPairingNondegenerateInvariance
public import P.Zeta.C.CoverThresholdParameterBounds
public import P.Zeta.U.UniformLocalCoverBoxCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverAssembly

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem boxCondition_of_fixedSiteProfile (E : ZeroDensityData2 L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (hSigmaNonneg9 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (hLeA2 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (hProfile2 : GaloisWeightFamily.On2 E.g m (E.weight3 (E.fixedSiteProfile σ (m / 2)))) :
    E.admissibleWeight m s (E.fixedSiteProfile σ (m / 2)) := by
  classical
  have hWitness : ∀ τ j d, ((E.fixedSiteProfile σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold ZeroDensityData2.fixedSiteProfile
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (hSigmaNonneg9 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, hProfile2, ?_⟩
  · rw [← NNReal.coe_le_coe, hWitness, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans hLeA2
    · norm_num
  · unfold ZeroDensityData2.fixedSiteProfile
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [hWitness]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((hSigmaNonneg9 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold ZeroDensityData2.weight3 ZeroDensityData2.weightLevelSet
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.fixedSiteProfile σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, hWitness, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans hLeA2
        calc E.fixedSiteProfile σ (m / 2) τ j k * (E.bandSet j).indicator 1 μ
            ≤ 1 * (E.bandSet j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.fixedSiteProfile σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, hWitness, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold ZeroDensityData2.classMass
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V),
            (if x.2 < E.index7 ∧ E.frobeniusNormalize (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem scaled_weight_le_of_bound (E : ZeroDensityData2 L) {s : ℝ} {v : ZeroDensityData2.WeightProfile L} (hs : 0 ≤ s)
    (hWitness : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.weight3 v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.index7, μ ∈ E.bandSet j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.weight3 v τ k μ = v τ j k := by
      unfold ZeroDensityData2.weight3
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ hIndexNe
        have hn : μ ∉ E.bandSet j' := fun h' => hIndexNe (ZeroDensityData2.FixedSiteApproximation.ProfileQuadraticForm.block_index_unique E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact hWitness τ j k
  · push_neg at h
    have he : E.weight3 v τ k μ = 0 := by
      unfold ZeroDensityData2.weight3
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end ZetaTheory.LocalCoverAssembly

end

namespace ZetaTheory.LocalCoverBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem doubleLowerThreshold (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp, (∀ k, (R.L' p).SizeParams Support2.exponentBound ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q) ∧
    ∀ b : Fin Support2.I, ∃ v : ZeroDensityData2.WeightProfile L,
      (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) v ∧
      (R.L' p).liftStable Support2.exponentBound (Support2.exponentBound / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).weight3 v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).weight3 v τ j μ : ℝ) ≤ Support2.scaledWeightPerPrime p.1) ∧
      ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
        haveI := Support2.qNeZero
        ((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 v) + (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) -
            Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
            (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
              ((R.chain2 p.1).nu2 ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 v) Support2.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨indexSet, hI⟩ := ZeroDensityData2.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := LocalCoverAssembly.eventual_parameter_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := LocalCoverAssembly.local_cover_box_condition_uniform hH k' β₀ A a K₀ Q cH
  refine ⟨max (max indexSet c₁) (max c₂ c₃), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hx₃⟩ := h₃ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun Support2 R hx p => ?_⟩
  have hx1 : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hOneLeX : (1 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hInitialCondition, hSecondaryCondition, -, -, hAdm, -, hContextValid, -, -, -, hComponentBound, -⟩ := hx₁ Support2 R hx1
  obtain ⟨hm1, hLocalBound, hLocalSpec, hLocalCondition, hpc⟩ := hx₂ Support2 R hx2 p
  have hWithinBounds : (R.L' p).withinBounds indexSet := ZeroDensityData2.withinBounds.mono (le_trans (by omega) hc) (R.hPlanWithinBounds p.1 p.2)
  have hmn : Support2.exponentBound ≤ (R.L' p).sc.n := by exact_mod_cast hLocalBound.trans (R.L' p).hZLeNPrime
  have hOneLeQMem : 1 ≤ Support2.exponentBound := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).index7 + 1),
      ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, R.S k.1 ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (Support2.exponentBound : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b
            (fun k => R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := hSecondaryCondition p b τ u
  have hHalfNonneg : (0 : ℝ) ≤ (Support2.exponentBound : ℝ) / 2 := by positivity
  have hFlatLeHalf : ∀ (k : R.ComponentIndex2) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat Support2.a₀ (R.S k) τ j ≤ Support2.exponentBound / 2 := by
    intro k τ j
    have h : ((R.L' p).flat Support2.a₀ (R.S k) τ j : ℝ) ≤ (Support2.exponentBound : ℝ) / 2 :=
      FlattenedStepBounds.flat_le_of_shifted_sum_le (hInitialCondition p (R.pieceBlock k)) hHalfNonneg (hM (R.pieceBlock k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat Support2.a₀ (R.S k) τ j : ℝ) * 2 ≤ Support2.exponentBound)
  have hFlatSizeParams : ∀ k, (R.L' p).SizeParams Support2.exponentBound ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q := fun k =>
    ⟨hOneLeQMem, hmn, hLocalBound, ZeroDensityData2.SliceDecomposition.hMapLevels (R.L' p) (fun τ j => (hFlatLeHalf k τ j).trans (Nat.div_le_self _ _)), hAdm⟩
  refine ⟨hFlatSizeParams, fun b => ?_⟩
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 ≤ Support2.a₀ := by
    show 0 ≤ Support2.h * Support2.x
    exact mul_nonneg hh.le (by linarith)
  have hTwoAZeroNonneg : 0 ≤ 2 * Support2.a₀ := by linarith
  have hcard : (Fintype.card {k : R.ComponentIndex2 // R.pieceBlock k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) hComponentBound
  have hdisj : ∀ k k' : {k : R.ComponentIndex2 // R.pieceBlock k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat Support2.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat Support2.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' hPieceNe τ j
    by_cases h : (R.L' p).flat Support2.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (FlattenedStepBounds.flat_eq_zero_of_disjoint_support (hInitialCondition p b) hPieceNe τ j h)
  have hFlatPairCondition : ∀ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat Support2.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat Support2.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).frobeniusNormalize x = (R.L' p).frobeniusNormalize y → x = y :=
    fun k x y hx hy ht => ZeroDensityData2.frobenius_normalize_injective_on_support (hInitialCondition p b) k hx hy ht
  have hFlatFamilyBound : ∀ V, (R.L' p).classMass
      (ZeroDensityData2.sumDepths fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => (R.L' p).flat Support2.a₀ (R.S k.1)) V ≤
        Support2.exponentBound / 2 := by
    intro V
    have h : ((R.L' p).classMass
        (ZeroDensityData2.sumDepths fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => (R.L' p).flat Support2.a₀ (R.S k.1)) V : ℝ) ≤
          (Support2.exponentBound : ℝ) / 2 := FlattenedStepBounds.aggregate_sum_flat_le (hInitialCondition p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).classMass
      (ZeroDensityData2.sumDepths  fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => (R.L' p).flat Support2.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        Support2.exponentBound)
  obtain ⟨σ, hSigmaNonneg9, hSigmaSpec, hProfile2, hWeightCondition, hMainBound⟩ := hI (R.L' p) hWithinBounds (ι := {k : R.ComponentIndex2 // R.pieceBlock k = b})
    (Support2.exponentBound / 2) Support2.exponentBound (Support2.exponentBound / 2) (fun k => (R.L' p).flat Support2.a₀ (R.S k.1)) (2 * Support2.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) hLocalBound hmn (fun k τ j => hFlatLeHalf k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj hFlatPairCondition hFlatFamilyBound (fun k τ j h => (hpc k.1 τ j h).2) hLocalCondition hTwoAZeroNonneg
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).primeBound
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / (R.L' p).P ≤ Support2.scaledWeightPerPrime p.1 := by
    have h2 : ((Support2.exponentBound / 2 : ℕ) : ℝ) * 2 ≤ Support2.exponentBound := by exact_mod_cast Nat.div_mul_le_self Support2.exponentBound 2
    show _ ≤ (Support2.exponentBound : ℝ) * Support2.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have hFiltrationEstimate := LocalCoverAssembly.boxCondition_of_fixedSiteProfile (R.L' p) σ hLocalSpec hSigmaNonneg9 hSigmaSpec hLocalCondition hs hProfile2
  refine ⟨(R.L' p).fixedSiteProfile σ (Support2.exponentBound / 2), hFiltrationEstimate, hWeightCondition,
    LocalCoverAssembly.scaled_weight_le_of_bound (R.L' p) (le_trans (le_trans (hSigmaNonneg9 (1, 0) 0) (hSigmaSpec _ _)) hs) hFiltrationEstimate.2.2.1,
    fun X blockPoints hXCondition => ?_⟩
  haveI := Support2.qNeZero
  have hEachNondegenerate : ∀ k, Uniform2 (X k) := by
    have h1 : Uniform2 fun o k => X k o := (nondegenerate_pair_iff.1 hXCondition).1
    exact ((nondegenerate_family_iff (E := X)).1 h1).1
  obtain ⟨indepFamily, hFamilyNondegenerate, -⟩ := exists_nondegenerate_indep (ResidueVector Support2.w.D Support2.q) (FiniteProbability.loc_const ())
  have hSigmaSizeParams : (R.L' p).SizeParams Support2.exponentBound ((R.L' p).weight3 ((R.L' p).fixedSiteProfile σ (Support2.exponentBound / 2))) Support2.q :=
    ⟨hOneLeQMem, hmn, hLocalBound, hProfile2, hAdm⟩
  have hDoubleHalfSize : (R.L' p).IsAdmissibleModulus3 Support2.exponentBound (2 * (Support2.exponentBound / 2)) Support2.q := by
    have h := ((hContextValid p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).primeBound
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le Support2.exponentBound 2
  have hm := hMainBound Support2.q indepFamily hAdm hDoubleHalfSize (hContextValid p).2.2.2 hFamilyNondegenerate
  have hl := hx₃ Support2 R hx3 p b σ hSigmaNonneg9 hSigmaSpec indepFamily hFamilyNondegenerate
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
      (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
        ((R.chain2 p.1).nu2 ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 ((R.L' p).fixedSiteProfile σ (Support2.exponentBound / 2))) Support2.q (X k)))) =
      ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
        (R.L' p).S.b ((R.L' p).ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k.1))) Support2.q indepFamily)
          ((R.L' p).S.nu2 ((R.L' p).A • (R.L' p).ℛ.evalOrZero ((R.L' p).weight3 ((R.L' p).fixedSiteProfile σ (Support2.exponentBound / 2))) Support2.q indepFamily)) := by
    rw [FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact extendedGroupLaw (R.L' p) (hFlatSizeParams k.1) hSigmaSizeParams (R.L' p).A hFamilyNondegenerate (hEachNondegenerate k.1)
  have hidx : (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) = (R.L' p).weightedShiftCorrelation
      (ZeroDensityData2.sumDepths fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => (R.L' p).flat Support2.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end ZetaTheory.LocalCoverBounds
