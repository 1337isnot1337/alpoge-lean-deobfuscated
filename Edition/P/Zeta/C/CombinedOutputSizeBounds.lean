/- Reading edition
Shows that combined outputs plus scaled shifted partitions have vanishing first moment and
norm from zero at most Z^(κ+2), for profiles with bounded fibre depth and scale at most
one.
-/

module
public import P.Zeta.F.FibrewiseDepthAggregation
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.Zeta.P.PolarFirstMomentAndGramCentering
public import P.ZeroEstimates.C.CompositeModulusDigitApproximation
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.BlockPairingEstimates.ScaledLogSizeBounds2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shifted_sum_zero_moment_and_norm_le : ∀ integerShift : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (Θ : ι → GaloisWeightFamily L) (s : ℝ≥0), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → DepthProfile L, (∀ b τ j, ZeroDensityData2.fibreDepthSum matrixBlock f b τ j ≤ m) →
      (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints).mean2 = 0 ∧
      norm2 (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ (integerShift + 2) ∧
      (E.combinedOutput Θ (fun _ => q') blockPoints ⊞₂ s • E.shiftedPartition2 matrixBlock X blockPoints).mean2 = 0 ∧
      norm2 (E.combinedOutput Θ (fun _ => q') blockPoints ⊞₂ s • E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ (integerShift + 2) := by
  intro integerShift
  obtain ⟨cn, hn⟩ := norm_sum_gather_le (L := L) integerShift
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF Θ s hS hs1 f hFSpec
  have hU := (ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF).1
  obtain ⟨hm1, hMoment, -, hIndexCard, -, hModel, -, -, hPrimeAux, -, -, -⟩ := id hF
  have hUp : Uniform2 (pair2 (fun o b => blockPoints b o) (fun o k => E.shiftByLift matrixBlock X blockPoints k o)) := hU
  have hUT := Uniform2.toPaired hUp
  have hUT' := Uniform2.snd hUp
  have hEachNondeg : ∀ b, Uniform2 (blockPoints b) := fun b => Uniform2.one2 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast hMoment.trans E.hZLeNPrime
  have hSizeLevel : ∀ b, E.SizeParams m (E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b)) q' := fun b =>
    size_params_of_level_bound (E := E) (ZeroDensityData2.fibreDepthSum matrixBlock f b) (hFSpec b) hm1 hmn hMoment hPrimeAux
  have hWeightLevelSetSpec : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, (hSizeLevel b).2.2.2.1⟩
  have hThetaSpec : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hS b⟩
  have hloc : Loc (fun o k => E.shiftByLift matrixBlock X blockPoints k o) := hUT'.1
  have hBlockInFixedPolar : InFixedPolar (E.shiftedPartition2 matrixBlock X blockPoints) := polar_partitionElement hloc
  have hNB : InFixedPolar (E.fibreGatherSum matrixBlock f q' blockPoints) :=
    ZeroEstimates.Field.Quantitative2.ExtensionBounds3.inFixedPolar_finset_sum E.w Finset.univ _ fun b => E.ℛ.outputNode (blockPoints b) (hWeightLevelSetSpec b) hPrimeAux (hEachNondeg b)
  have hThetaInFixedPolar : InFixedPolar (E.combinedOutput Θ (fun _ => q') blockPoints) :=
    ZeroEstimates.Field.Quantitative2.ExtensionBounds3.inFixedPolar_finset_sum E.w Finset.univ _ fun b => E.ℛ.outputNode (blockPoints b) (hThetaSpec b) hPrimeAux (hEachNondeg b)
  have hExtBlock := ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hBlockInFixedPolar
  have hExtNB := ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hNB
  have hExtTheta := ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hThetaInFixedPolar
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ integerShift := one_le_pow₀ hOneLeZ
  have hBlockNormSqEq : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ^ 2 = E.entropyBudget κ q := by
    rw [show E.shiftedPartition2 matrixBlock X blockPoints = partitionValue E.w.W (fun o k => E.shiftByLift matrixBlock X blockPoints k o) from rfl,
      norm_partition_sq_eq_log_card E _ hUT', ZeroDensityData2.entropyBudget, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hNormLe : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ integerShift := by
    have h2 : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ^ 2 ≤ (E.Z ^ integerShift) ^ 2 := by
      rw [hBlockNormSqEq]; nlinarith
    nlinarith
  have hScaledNormLe2 : norm2 (s • E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ integerShift := by
    rw [MetricCone.normOf_smul]
    have h0 : 0 ≤ norm2 (E.shiftedPartition2 matrixBlock X blockPoints) := normOf_nonneg _
    calc (s : ℝ) * norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ≤ 1 * norm2 (E.shiftedPartition2 matrixBlock X blockPoints) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ integerShift := by rw [one_mul]; exact hNormLe
  have hnB : norm2 (E.fibreGatherSum matrixBlock f q' blockPoints) ≤ E.Z ^ (integerShift + 1) :=
    hn E hE m (fun b => E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b)) (fun _ => q') blockPoints hIndexCard hSizeLevel hEachNondeg
  have hThetaNormLe : norm2 (E.combinedOutput Θ (fun _ => q') blockPoints) ≤ E.Z ^ (integerShift + 1) :=
    hn E hE m Θ (fun _ => q') blockPoints hIndexCard (fun b => ⟨hm1, hmn, hMoment, hS b, hPrimeAux⟩) hEachNondeg
  have hsum : E.Z ^ (integerShift + 1) + E.Z ^ integerShift ≤ E.Z ^ (integerShift + 2) := by
    have e : E.Z ^ (integerShift + 2) - (E.Z ^ (integerShift + 1) + E.Z ^ integerShift) = E.Z ^ integerShift * (E.Z * (E.Z - 1) - 1) := by ring
    have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
    have : 0 ≤ E.Z ^ integerShift * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Filtration2.degree_box, hExtNB, hExtBlock, add_zero]
  · exact (ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le _ _).trans ((add_le_add hnB hNormLe).trans hsum)
  · rw [Filtration2.degree_box, Filtration2.degree_smul, hExtTheta, hExtBlock, mul_zero, add_zero]
  · exact (ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le _ _).trans ((add_le_add hThetaNormLe hScaledNormLe2).trans hsum)

end ZetaTheory.BlockPairingEstimates.ScaledLogSizeBounds2

end
