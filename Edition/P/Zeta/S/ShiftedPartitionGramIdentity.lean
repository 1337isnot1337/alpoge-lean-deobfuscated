/- Reading edition
Computes the Gram pairing of the shifted partition with the paired profile sum as s times
the entropy budget, and derives a matching lower bound on the comparison quantity under a
band hypothesis.
-/

module
public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
public import P.Zeta.P.PolarFirstMomentAndGramCentering

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.BlockPairingEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_shifted_partition_eq (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (matrixBlock : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (integerShift : ℕ) (hF : E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints) (Θ : ι → GaloisWeightFamily L) (s : ℝ)
    (hProfile2 : ∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) (hs : 0 ≤ s) :
    pairing2 (E.shiftedPartition2 matrixBlock X blockPoints) (E.pairedProfileSum matrixBlock Θ s X blockPoints) = s * E.entropyBudget κ q := by
  have hU := (ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF).1
  obtain ⟨hm1, hmLeN, -, -, -, -, -, -, hFamilySpec, -, -, -⟩ := hF
  set T : SampleDomain → ι → ResidueVector E.w.D q' := fun o b => blockPoints b o with hTEq4
  set T' : SampleDomain → κ → ResidueVector E.w.D q := fun o k => E.shiftByLift matrixBlock X blockPoints k o with hTPrimeDef
  have hUp : Uniform2 (pair2 T T') := hU
  have hUT : Uniform2 T := Uniform2.toPaired hUp
  have hUT' : Uniform2 T' := Uniform2.snd hUp
  have hEachNondeg : ∀ b, Uniform2 (blockPoints b) := fun b => Uniform2.one2 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast hmLeN.trans E.hZLeNPrime
  have hThetaSpec : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hProfile2 b⟩
  have hGatherFixed : ∀ b, Invariant2 T (E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) := by
    intro b g hg
    refine E.ℛ.fix (blockPoints b) (hThetaSpec b) hFamilySpec (hEachNondeg b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have hBoxSumFixed : Invariant2 T (coneSum Finset.univ fun b => E.A • E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) :=
    (stabilizer_fixed_closed_subcone T).1.coneSum fun b _ => (stabilizer_fixed_closed_subcone T).1.smul _ _ (hGatherFixed b)
  have hloc : Loc T' := hUT'.1
  have hMatrixBlockFixed : Invariant2 T' (E.shiftedPartition2 matrixBlock X blockPoints) := partitionElement_fixedByStabilizer hloc
  have hN : InFixedPolar (E.shiftedPartition2 matrixBlock X blockPoints) := polar_partitionElement hloc
  haveI := E.w.toExt.isDense
  have h0 : pairing2 (E.shiftedPartition2 matrixBlock X blockPoints) (coneSum Finset.univ fun b => E.A • E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) = 0 :=
    gram_eq_zero_of_indep (Uniform2.linear_independent_of_cover hUp).symm hN hMatrixBlockFixed hBoxSumFixed
  have hn : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ^ 2 = E.entropyBudget κ q := by
    rw [show E.shiftedPartition2 matrixBlock X blockPoints = partitionValue E.w.W T' from rfl, norm_partition_sq_eq_log_card E T' hUT', entropyBudget, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.pairedProfileSum matrixBlock Θ s X blockPoints =
      s.toNNReal • E.shiftedPartition2 matrixBlock X blockPoints ⊞₂ coneSum Finset.univ (fun b => E.A • E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) := by
    rw [pairedProfileSum, box_comm]
  rw [hu, AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation.gram_smul_self_box_add, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem model_integral_pos (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.entropyBudget κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.shiftedPartition2 matrixBlock X blockPoints) (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) := by

  intro integerShift k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s hProfile2 hLocal hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.stageFactor.inner_le_busemann (E.shiftedPartition2 matrixBlock X blockPoints) (E.pairedProfileSum matrixBlock Θ s X blockPoints)).1
  have hloc : Loc (fun o k => E.shiftByLift matrixBlock X blockPoints k o) :=
    (ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF).1.1.comp Prod.snd
  have hN : InFixedPolar (E.shiftedPartition2 matrixBlock X blockPoints) := polar_partitionElement hloc
  have hm := ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hN
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  rw [ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.gram_centered_eq_of_firstMoment_zero E.w.toExt hm,
    gram_shifted_partition_eq E matrixBlock m q q' X blockPoints integerShift hF Θ s hProfile2 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end ZetaTheory.BlockPairingEstimates

end
