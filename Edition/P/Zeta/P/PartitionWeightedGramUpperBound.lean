/- Reading edition
Bounds a transformed Gram pairing under cardinality, radius, scale, size, stability,
and uniformity hypotheses. The first side adds the partition value. The second adds
its scaled copy. The mass term covers the second profile family only.
Warnings: `hmono` is the self energy Gram bound, not monotonicity. `hm2` bounds
the logarithm of the partition cardinality. In the proof, `c` is a bound constant.
The second profile family is then called `c'`.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.G.GramBoundBySelfEnergySum
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.P.PolarAndStabilizerCoverEstimates
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_le_mass_add_scaled_log_card : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → Uniform2 (fun ω => ((fun i => X i ω), V ω)) →
      pairing2 (E.S.reduce2 (E.combinedOutput b q X ⊞₂ partitionValue E.w.W V)) (E.S.reduce2 (E.combinedOutput c q X ⊞₂ s • partitionValue E.w.W V)) ≤
        ∑ i, totalWeightSum m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := gram_le_sum_self_energy (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr hm2 _hs hb hc hGood hValid htop hU
  classical
  set jointX : SampleDomain → ∀ i, ResidueVector E.w.D (q i) := fun o i => X i o with hXAux6
  set A := E.combinedOutput b q X with hA
  set C := E.combinedOutput c' q X with hC
  set F := partitionValue E.w.W V with hF
  have hXJointlyNondegenerate : E.jointlyNondegenerate X := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hU
  have hSelfEnergyGramBoundApplied := hmono E hE m r b c' q X hι hr hb hc hGood hValid htop hXJointlyNondegenerate
  have hCoverConsequence := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_pair_swap hU
  have hIndependence := AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hU
  have hLocV : AuxiliaryTheory.PrimeCoordinates.Loc V := (AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hU).1
  have hNondegX : ∀ i, Uniform2 (X i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hXJointlyNondegenerate).1 i
  have hShiftChainOfSpec : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  have hAFixedByStabilizer : AuxiliaryTheory.PrimeCoordinates.Invariant2 jointX A := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (hShiftChainOfSpec (hb i)) (hb i).2.2.2.2 (hNondegX i)).mono (fun o o' h => congrFun h i)
  have hCFixedByStabilizer : AuxiliaryTheory.PrimeCoordinates.Invariant2 jointX C := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (hShiftChainOfSpec (hc i)) (hc i).2.2.2.2 (hNondegX i)).mono (fun o o' h => congrFun h i)
  have hAInFixedPolar : InFixedPolar A := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (X i) (hShiftChainOfSpec (hb i)) (hb i).2.2.2.2 (hNondegX i)
  have hCInFixedPolar : InFixedPolar C := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (X i) (hShiftChainOfSpec (hc i)) (hc i).2.2.2.2 (hNondegX i)
  have hFFixedByStabilizer : AuxiliaryTheory.PrimeCoordinates.Invariant2 V F := AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer hLocV
  have hFInAdaptedPathRange : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData F := ZeroEstimates.Field.Quantitative2.partition_element_output hLocV
  have hFInFixedPolar : InFixedPolar F := hFInAdaptedPathRange.outputNode
  have hSmulF : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (s • F) := hFInAdaptedPathRange.smul s
  obtain ⟨u1, hu1, hUnitGradingSpec, hUpperTailsOne, hCancelsOne⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hCoverConsequence (1 : ℝ≥0)
  obtain ⟨scaledGrading, hu2, hScaledGradingSpec, hUpperTailsSmul, hCancelsSmul⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hCoverConsequence s
  simp only [one_smul] at hUnitGradingSpec hUpperTailsOne hCancelsOne
  have hCancelsFA : Filtration2.CancelsOnSteps F u1 A := hCancelsOne A hAInFixedPolar hAFixedByStabilizer
  have hCancelsFC : Filtration2.CancelsOnSteps F u1 C := hCancelsOne C hCInFixedPolar hCFixedByStabilizer
  have hCancelsFSmul : Filtration2.CancelsOnSteps F u1 (s • F) := hUnitGradingSpec.compatible_smul hUnitGradingSpec.compatible_left s
  have hCancelsSmulA : Filtration2.CancelsOnSteps (s • F) scaledGrading A := hCancelsSmul A hAInFixedPolar hAFixedByStabilizer
  have hCancelsSmulC : Filtration2.CancelsOnSteps (s • F) scaledGrading C := hCancelsSmul C hCInFixedPolar hCFixedByStabilizer
  have hCancelsSmulF : Filtration2.CancelsOnSteps (s • F) scaledGrading F := hUpperTailsSmul F hFFixedByStabilizer
  have hTransferFA := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hFInAdaptedPathRange hu1 hUnitGradingSpec hCancelsFA
  have hTransferFC := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hFInAdaptedPathRange hu1 hUnitGradingSpec hCancelsFC
  have hTransferFSmul := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hFInAdaptedPathRange hu1 hUnitGradingSpec hCancelsFSmul
  have hTransferSmulA := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hSmulF hu2 hScaledGradingSpec hCancelsSmulA
  have hTransferSmulC := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hSmulF hu2 hScaledGradingSpec hCancelsSmulC
  have hTransferSmulF := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hSmulF hu2 hScaledGradingSpec hCancelsSmulF
  have hUnitGradingResult := ZetaTheory.ImportedHeightTransferSite.isOpposite_reduce E.S hFInAdaptedPathRange hu1 hUnitGradingSpec
  have hScaledGradingResult := ZetaTheory.ImportedHeightTransferSite.isOpposite_reduce E.S hSmulF hu2 hScaledGradingSpec
  have hz : ∀ {Y : E.w.W.M.F}, AuxiliaryTheory.PrimeCoordinates.Invariant2 jointX Y → InFixedPolar Y → pairing2 Y F = 0 := by
    intro Y hY hYAux
    have h2 := ZeroEstimates.Field.Quantitative2.LocalEstimates9.gram_box_of_indep2 E.w.toLocalExpansionData hIndependence (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, hYAux⟩ (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData jointX)
      (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData V) ⟨hFFixedByStabilizer, hFInFixedPolar⟩
    simpa using h2
  have hH : norm2 F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [AuxiliaryTheory.PrimeCoordinates.normFromZero_partitionElement_sq hLocV, AuxiliaryTheory.PrimeCoordinates.Uniform2.H (AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hU)]
  have hGramCFZero : pairing2 (E.S.reduce2 C) (E.S.reduce2 F) = 0 := by rw [hTransferFC.2.1]; exact hz hCFixedByStabilizer hCInFixedPolar
  have hGramASmulFZero : pairing2 (E.S.reduce2 A) (E.S.reduce2 (s • F)) = 0 := by
    rw [hTransferSmulA.2.1, MetricCone.inner_smul_right2, hz hAFixedByStabilizer hAInFixedPolar, mul_zero]
  have hGramFSmulFEq : pairing2 (E.S.reduce2 F) (E.S.reduce2 (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [hTransferSmulF.2.1, MetricCone.inner_smul_right2, MetricCone.inner_self, hH]
  have e1 : pairing2 (E.S.reduce2 A ⊞₂ E.S.reduce2 F) (E.S.reduce2 C ⊞₂ E.S.reduce2 (s • F)) =
      pairing2 (E.S.reduce2 A ⊞₂ E.S.reduce2 F) (E.S.reduce2 C) + pairing2 (E.S.reduce2 A ⊞₂ E.S.reduce2 F) (E.S.reduce2 (s • F)) :=
    hScaledGradingResult.inner_box_left_of_compatible hTransferSmulC.1 (hScaledGradingResult.compatible_box hTransferSmulA.1 hTransferSmulF.1)
  have e2 : pairing2 (E.S.reduce2 C) (E.S.reduce2 A ⊞₂ E.S.reduce2 F) = pairing2 (E.S.reduce2 C) (E.S.reduce2 A) + pairing2 (E.S.reduce2 C) (E.S.reduce2 F) :=
    hUnitGradingResult.inner_box_left_of_compatible hTransferFA.1 hTransferFC.1
  have hGramSmulFAddEq : pairing2 (E.S.reduce2 (s • F)) (E.S.reduce2 A ⊞₂ E.S.reduce2 F) =
      pairing2 (E.S.reduce2 (s • F)) (E.S.reduce2 A) + pairing2 (E.S.reduce2 (s • F)) (E.S.reduce2 F) :=
    hUnitGradingResult.inner_box_left_of_compatible hTransferFA.1 hTransferFSmul.1
  rw [hTransferFA.2.2, hTransferSmulC.2.2, e1, MetricCone.inner_comm (E.S.reduce2 A ⊞₂ E.S.reduce2 F) (E.S.reduce2 C), e2,
    MetricCone.inner_comm (E.S.reduce2 A ⊞₂ E.S.reduce2 F) (E.S.reduce2 (s • F)), hGramSmulFAddEq, MetricCone.inner_comm (E.S.reduce2 C) (E.S.reduce2 A),
    MetricCone.inner_comm (E.S.reduce2 (s • F)) (E.S.reduce2 A), MetricCone.inner_comm (E.S.reduce2 (s • F)) (E.S.reduce2 F), hGramCFZero, hGramASmulFZero, hGramFSmulFEq]
  linarith

end ZetaTheory.ZeroDensityData2

end
