/- Reading edition
Proves an asymptotic approximation for the Gram pairing between the arithmetic
uniformization of a variable and a transferred three-term sum involving a modularly
shifted assembled variable, matching the profile weight up to an inverse power.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.M.MixedRadixShiftedAssembly
public import P.Zeta.R.ReductionGramEstimates
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AssembledProfileSwap
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_shifted_assembled_sum_approx : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |pairing2 (E.S.stepFiber X) (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂
        E.combinedOutput b (fun _ => E.P ^ e) T)) - totalWeightSum m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr hEParam _hs hsBound3 hf₀ _hf₁ hf₁ hfb _hr₀ hrOne hXSpec4 hYSpec5 hHSpec3 hU
  classical
  have hUAux := ShiftedAssembly.nondegenerate_add_assembled E r e X Y H T hEParam hU
  set W := E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.evalOrZero s₁ _ W with hA₁
  set A₀ := E.ℛ.evalOrZero s₀ _ X with hA₀
  set A₂ := E.combinedOutput b (fun _ => E.P ^ e) T with hA₂
  set F := partitionValue E.w.W X with hF
  have hXNondeg : Uniform2 X := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hUAux
  have hVU := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hUAux
  have hWU : Uniform2 W := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun ω z => T z ω) hVU
  have hTU : Uniform2 (fun ω z => T z ω) := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair (E := W) hVU
  have hTi : ∀ z, Uniform2 (T z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := T)).1 hTU).1 z
  have hShiftChainOfSpec : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  have hXFixedByAZero : AuxiliaryTheory.PrimeCoordinates.Invariant2 X A₀ := E.ℛ.fix X (hShiftChainOfSpec hf₀) hf₀.2.2.2.2 hXNondeg
  have hN₀ : InFixedPolar A₀ := E.ℛ.outputNode X (hShiftChainOfSpec hf₀) hf₀.2.2.2.2 hXNondeg
  have hWTFixedByAOne : AuxiliaryTheory.PrimeCoordinates.Invariant2 (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (hShiftChainOfSpec hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : InFixedPolar A₁ := E.ℛ.outputNode W (hShiftChainOfSpec hf₁) hf₁.2.2.2.2 hWU
  have hWTFixedByATwo : AuxiliaryTheory.PrimeCoordinates.Invariant2 (fun ω => (W ω, fun z => T z ω)) A₂ :=
    ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 E.w _ fun i _ =>
      (E.ℛ.fix (T i) (hShiftChainOfSpec (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : InFixedPolar A₂ := ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.in_fixed_polar_finset_box_sum E.w _ fun i _ =>
    E.ℛ.outputNode (T i) (hShiftChainOfSpec (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have hLocX : AuxiliaryTheory.PrimeCoordinates.Loc X := hXNondeg.1
  have hXFixedByF : AuxiliaryTheory.PrimeCoordinates.Invariant2 X F := AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer hLocX
  have hFQuantitative : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData F := ZeroEstimates.Field.Quantitative2.partition_element_output hLocX
  have hFCondition : InFixedPolar F := hFQuantitative.outputNode
  obtain ⟨u₁, hu₁, ho₁, hCancels, hUpperTails⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hUAux (1 : ℝ≥0)
  simp only [one_smul] at ho₁ hCancels hUpperTails
  have hK₀ : Filtration2.CancelsOnSteps F u₁ A₀ := hCancels A₀ hXFixedByAZero
  have hK₁ : Filtration2.CancelsOnSteps F u₁ A₁ := hUpperTails A₁ hN₁ hWTFixedByAOne
  have hK₂ : Filtration2.CancelsOnSteps F u₁ A₂ := hUpperTails A₂ hN₂ hWTFixedByATwo
  have hBoxCancels : Filtration2.CancelsOnSteps F u₁ (A₁ ⊞₂ A₀) := ho₁.compatible_box hK₁ hK₀
  have hGradingSumCondition : Filtration2.CancelsOnSteps F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.compatible_box hBoxCancels hK₂
  have R := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hFQuantitative hu₁ ho₁ hGradingSumCondition
  have hCoverSymm := (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hUAux).symm
  have hz : ∀ {y : E.w.W.M.F}, AuxiliaryTheory.PrimeCoordinates.Invariant2 (fun ω => (W ω, fun z => T z ω)) y → InFixedPolar y → pairing2 y F = 0 := by
    intro y hy hYAux
    have h2 := ZeroEstimates.Field.Quantitative2.LocalEstimates9.gram_box_of_indep2 E.w.toLocalExpansionData hCoverSymm (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, hYAux⟩ (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData _) (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData X)
      ⟨hXFixedByF, hFCondition⟩
    simpa using h2
  have key : pairing2 (E.S.stepFiber X) (E.S.reduce2 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = pairing2 A₀ F := by
    change pairing2 (E.S.reduce2 F) (E.S.reduce2 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [MetricCone.inner_comm (E.S.reduce2 F), R.2.1, MetricCone.inner_comm _ F, ho₁.inner_box_of_compatible hBoxCancels hK₂,
      ho₁.inner_box_of_compatible hK₁ hK₀, MetricCone.inner_comm F A₁, hz hWTFixedByAOne hN₁, MetricCone.inner_comm F A₂, hz hWTFixedByATwo hN₂,
      MetricCone.inner_comm F A₀]
    ring
  have hm := ZetaTheory.RealizationSystem.ReductionGramEstimates.abs_gram_gather_partition_sub_mass_le E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (hShiftChainOfSpec hf₀) hf₀.2.2.2.2 hXNondeg
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega : k + 2 ≠ 0)) hE.2.1
  have hTPos : 0 < E.sc.T := by linarith
  have hTPowBound : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.width_params_exist.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hTPowBound) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end ZetaTheory.ZeroDensityData2.AssembledProfileSwap

end
