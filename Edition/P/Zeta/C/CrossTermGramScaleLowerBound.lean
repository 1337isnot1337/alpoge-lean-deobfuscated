/- Reading edition
Proves a lower bound of minus the scale error times T squared on the Gram pairing between
an isolated gathered term and the complementary box sum with scaled shifted partition.
-/

module
public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.I.IndependentBoxSumGramAdditivity
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.G.GatheredPointGramLowerBounds
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling.CrossTermGram.KappaBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shifted_partition_sum_estimate : ∀ integerShift : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : GaloisWeightFamily L) (k₁ : κ), E.SizeParams m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (E.ℛ.evalOrZero a q (X k₁)) (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
          (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) := by
  intro integerShift
  refine ⟨integerShift + 1, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF Θ s hSCond hsA _ a k₁ hKOneCond
  classical
  haveI := E.w.isDense
  obtain ⟨hU, hUProp⟩ := coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  obtain ⟨_, _, hUNondeg3, _, _, hModel, _, hYPowMulLeQ, hModelCond, _, _, _⟩ := hF
  set k := matrixBlock k₁ with hk
  let Ab : SampleDomain → (κ → ResidueVector E.w.D q) := fun o j => E.shiftByLift matrixBlock X blockPoints j o
  let T : SampleDomain → ResidueVector E.w.D q' × (κ → ResidueVector E.w.D q) := fun o => (blockPoints k o, Ab o)
  let T' : SampleDomain → ({b // b ≠ k} → ResidueVector E.w.D q') := fun o b => blockPoints b.1 o
  let e₁ : (ι → ResidueVector E.w.D q') × (κ → ResidueVector E.w.D q) ≃
      (ResidueVector E.w.D q' × ({b // b ≠ k} → ResidueVector E.w.D q')) × (κ → ResidueVector E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => ResidueVector E.w.D q')) (Equiv.refl _)
  let e₂ : (ResidueVector E.w.D q' × ({b // b ≠ k} → ResidueVector E.w.D q')) × (κ → ResidueVector E.w.D q) ≃
      (ResidueVector E.w.D q' × (κ → ResidueVector E.w.D q)) × ({b // b ≠ k} → ResidueVector E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have hTTPairNondeg : Uniform2 (pair2 T T') := by
    have h := Locality.nondegenerate_comp_equiv hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : Uniform2 (fun o k' => X k' o) := Locality.nondegenerate_fst_of_pair (E' := fun o b => blockPoints b o) hUNondeg3
  have hRelationFamilyNondeg : Uniform2 (fun o b => blockPoints b o) := Locality.nondegenerate_snd_of_pair (E := fun o k' => X k' o) hUNondeg3
  have hXKOneNondeg : Uniform2 (X k₁) := ((nondegenerate_family_iff (E := fun k' => X k')).1 hUX).1 k₁
  have hRelationNondeg : ∀ b, Uniform2 (blockPoints b) := ((nondegenerate_family_iff (E := fun b => blockPoints b)).1 hRelationFamilyNondeg).1
  have hLocAb : Loc Ab := (Locality.nondegenerate_snd_of_pair (E := fun o b => blockPoints b o) hU).1
  have haSpec : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hKOneCond.1, hKOneCond.2.1, E.g, E.width_params_exist, E.hAdmit, hKOneCond.2.2.2.1⟩
  have hThetaCond : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b =>
    ⟨hKOneCond.1, hKOneCond.2.1, E.g, E.width_params_exist, E.hAdmit, hSCond b⟩
  set x := E.ℛ.evalOrZero a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.shiftedPartition2 matrixBlock X blockPoints with hx'
  set u' := coneSum (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) with hu'
  have hXDeterminedByT : determinedBy (X k₁) T := by
    intro ω ω' h
    apply (hUProp k₁).1 ω ω'
    have h1 : blockPoints k ω = blockPoints k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have hAbDeterminedByT : determinedBy Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : Invariant2 T x := (E.ℛ.fix (X k₁) haSpec hYPowMulLeQ hXKOneNondeg).mono hXDeterminedByT
  have hXInFixedPolar : InFixedPolar x := E.ℛ.outputNode (X k₁) haSpec hYPowMulLeQ hXKOneNondeg
  have hPartitionEq : E.shiftedPartition2 matrixBlock X blockPoints = partitionValue E.w.W Ab := rfl
  have hXPrimeFixed : Invariant2 T x' := by
    have h0 : Invariant2 T (E.shiftedPartition2 matrixBlock X blockPoints) := by rw [hPartitionEq]; exact (partitionElement_fixedByStabilizer hLocAb).mono hAbDeterminedByT
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have hXPrime2 : InFixedPolar x' := by rw [hx', hPartitionEq]; exact (polar_partitionElement hLocAb).smul t
  have hUPrimeFixed : Invariant2 T' u' := by
    refine ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 E.w _ fun b hb => ?_
    refine (E.ℛ.fix (blockPoints b) (hThetaCond b) hModelCond (hRelationNondeg b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have hUPrimeInFixedPolar : InFixedPolar u' :=
    ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.in_fixed_polar_finset_box_sum E.w _ fun b _ => E.ℛ.outputNode (blockPoints b) (hThetaCond b) hModelCond (hRelationNondeg b)
  have hZeroFixed : Invariant2 T' (0 : E.w.W.M.F) := by
    have h := ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [coneSum] using h
  have hZeroInFixedPolar : InFixedPolar (0 : E.w.W.M.F) := AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
  have hsplit := (fixed_box_of_eqv E.w hTTPairNondeg hxF hXPrimeFixed hZeroFixed hUPrimeFixed hXInFixedPolar hXPrime2 hZeroInFixedPolar hUPrimeInFixedPolar).2
  rw [AuxiliaryTheory.MetricCone.box_zero, AuxiliaryTheory.MetricCone.gram_zero_left4, add_zero] at hsplit
  have hgoal : pairing2 x (u' ⊞₂ x') = ↑t * pairing2 x (partitionValue E.w.W Ab) := by
    rw [AuxiliaryTheory.MetricCone.box_comm, hsplit, hx', hPartitionEq, AuxiliaryTheory.MetricCone.inner_smul_right2]
  rw [hgoal]
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hEntropyAbLeTSq : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → ResidueVector E.w.D q)) := ZeroEstimates.entropy_le_log_card hLocAb
    have h2 : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) = E.entropyBudget κ q := by
      simp only [ZeroDensityData2.entropyBudget, ResidueVector, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ integerShift ≤ E.sc.T :=
      (pow_le_pow_right₀ hOneLeZ (Nat.le_succ integerShift)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := ZetaTheory.RealizationSystem.GatheredGramLowerBounds.gram_partition_lower_bound E.ℛ hc1 haSpec hYPowMulLeQ hXKOneNondeg hLocAb hEntropyAbLeTSq
  have hTNonneg : (0 : ℝ) ≤ t := t.2
  have hTLeOne : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have hETSqNonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN hTNonneg
  have hTMulETSqLe := mul_le_mul_of_nonneg_right hTLeOne hETSqNonneg
  nlinarith

end ZetaTheory.PairedSumDecoupling.CrossTermGram.KappaBounds

end
