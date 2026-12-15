/- Reading edition
Proves an inverse-power-of-Z upper bound on the Gram pairing between the projection of an
isolated gathered term and the projection of the complementary box sum with scaled shifted
partition.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GramBoundAgainstStabilizerFixedElements
public import P.Zeta.D.DecoupledCompanionApproximation
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.C.CrossTermMomentAndNormBounds
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling.CrossTermGram.KappaBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_proj_cross_term_le : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁))) (E.S.reduce2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
               (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)) ≤ (E.Z ^ k)⁻¹ := by
  intro integerShift k
  obtain ⟨k', c₁, h₁⟩ := ZeroDensityData2.gram_le_of_fixed_and_approx_reduction (L := L) (integerShift + 2) k
  obtain ⟨c₂, h₂⟩ := PairedSumDecoupling.exists_decoupled_companion (L := L) integerShift
  obtain ⟨c₃, h₃⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) integerShift
  obtain ⟨c₄, h₄⟩ := CrossTermGram.shifted_partition_sum_norm_bound (L := L) integerShift
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s hOn hThetaAux hS hS' hr hsA _ k₁
  have hWithinFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinSecond : E.withinBounds c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hBoundsCThree : E.withinBounds c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hBoundsCFour : E.withinBounds c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hFamilySpec := PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  obtain ⟨Ê, hNewEnv, hNewEstimate⟩ := h₂ E hWithinSecond matrixBlock m q q' X blockPoints hF r hS' k₁
  obtain ⟨hm1, hMoment, hU, hι, -, hHAux, -, hYPowMulLeQ, hModelCond, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast hMoment.trans E.hZLeNPrime
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) E.width_params_exist.1.2.2.2.1
  have hAPos : (0 : ℝ) < (E.A : ℝ) := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) hZPos.le)]
    exact mul_pos (by linarith) hZPos
  have hBlockConditions : E.SizeParams m (Θ (matrixBlock k₁)) q := ⟨hm1, hmn, hMoment, hOn _, hYPowMulLeQ⟩
  have hThetaConditions : ∀ b, E.SizeParams m (Θ b) q' := fun b => ⟨hm1, hmn, hMoment, hOn b, hModelCond⟩
  have hThetaSpec : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hOn b⟩
  have hBlockEstimate := h₄ E hBoundsCFour matrixBlock m q q' X blockPoints hF Θ s hOn hsA (Θ (matrixBlock k₁)) k₁ hBlockConditions
  have hUX : Uniform2 (fun o k => X k o) :=
    Locality.nondegenerate_fst_of_pair (E := fun o k => X k o) (E' := fun o b => blockPoints b o) hU
  have hNondegSwap : Uniform2 (fun o b => blockPoints b o) :=
    Locality.nondegenerate_snd_of_pair (E := fun o k => X k o) (E' := fun o b => blockPoints b o) hU
  have hXNondeg : Uniform2 (X k₁) := (nondegenerate_family_iff.mp hUX).1 k₁
  obtain ⟨hEachBlockNondeg, hINeBot⟩ := (nondegenerate_family_iff (E := fun b => blockPoints b)).1 hNondegSwap
  have hNondegComb : Uniform2 (fun o k => E.shiftByLift matrixBlock X blockPoints k o) :=
    Locality.nondegenerate_snd_of_pair (E := fun o b => blockPoints b o) (E' := fun o k => E.shiftByLift matrixBlock X blockPoints k o) hFamilySpec.1
  set V : SampleDomain → (κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D q') :=
    fun o => ((fun k' => E.shiftByLift matrixBlock X blockPoints k' o), fun b => blockPoints b.1 o) with hVDef
  let unitFunEquiv : ResidueVector E.w.D q ≃ (Unit → ResidueVector E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hUnitFamilyNondeg : Uniform2 (fun o (_ : Unit) => X k₁ o) := Locality.nondegenerate_comp_equiv hXNondeg unitFunEquiv
  let copySumEquiv : ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D q')) ≃
      (Unit → ResidueVector E.w.D (E.P ^ r)) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : Uniform2 (fun o => ((fun _ : Unit => Ê o), V o)) := Locality.nondegenerate_comp_equiv hNewEnv copySumEquiv
  haveI := E.w.toExt.isDense
  obtain ⟨𝒦, hK, hKSpec, -⟩ := exists_flatSubcone_of_indep (W := E.w.W) hINeBot (x := fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b))
    (fun b => ⟨E.ℛ.outputNode _ (hThetaSpec b) hModelCond (hEachBlockNondeg b), E.ℛ.fix _ (hThetaSpec b) hModelCond (hEachBlockNondeg b)⟩)
  have hMapSubtypeEqFilter : (Finset.univ : Finset {b : ι // b ≠ matrixBlock k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ matrixBlock k₁ := by
    ext b; simp
  have hsub : coneSum (Finset.univ : Finset {b : ι // b ≠ matrixBlock k₁}) (fun i => E.ℛ.evalOrZero (Θ i.1) q' (blockPoints i.1)) =
      coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) := by
    rw [← hMapSubtypeEqFilter, DigitPartitionGeometry.cone_sum_map hK (Function.Embedding.subtype _) (fun i _ => hKSpec _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) = E.entropyBudget κ q := by
    rw [ZetaTheory.ZeroDensityData2.entropyBudget]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have hLogCardFunctionsLeZPow : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) ≤ E.Z ^ integerShift := hcard.trans_le hHAux
  have hCardOtherBlocksLeZPow : (Fintype.card {b : ι // b ≠ matrixBlock k₁} : ℝ) ≤ E.Z ^ integerShift :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have hRatioLeOne : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one hAPos).2 hsA)
  have hBoxSumCondition : E.IsFlatAt (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
      (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) := by
    have h := h₃ E hBoundsCThree (ν := {b : ι // b ≠ matrixBlock k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => blockPoints b.1) (fun _ => κ → ResidueVector E.w.D q) (fun _ o k => E.shiftByLift matrixBlock X blockPoints k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) hCardOtherBlocksLeZPow
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hOneLeZ)
      (fun b => hThetaConditions b.1) (fun b => hEachBlockNondeg b.1) (fun _ => hNondegComb) (fun _ => hLogCardFunctionsLeZPow) (fun _ => le_rfl) (fun _ => hRatioLeOne)
    rw [← hsub]
    simpa [Finset.univ_unique, ZeroDensityData2.shiftedPartition2] using h
  have hBoxSumFixed : Invariant2 V (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
      (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) := by
    have hb : Invariant2 V (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b))) :=
      (stabilizer_fixed_closed_subcone V).1.coneSum fun b hb => Invariant2.mono (E.ℛ.fix (blockPoints b) (hThetaSpec b) hModelCond (hEachBlockNondeg b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : Invariant2 V (E.shiftedPartition2 matrixBlock X blockPoints) := Invariant2.mono (partitionElement_fixedByStabilizer hNondegComb.1) fun ω ω' h => congrArg Prod.fst h
    exact (stabilizer_fixed_closed_subcone V).1.box _ hb _ ((stabilizer_fixed_closed_subcone V).1.smul _ _ hA)
  have hres := h₁ E hWithinFirst (ν := Unit) m r (fun _ => Θ (matrixBlock k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
      (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hOneLeZ) hMoment hr (fun _ => hBlockConditions)
    (fun _ => hThetaAux _) (fun _ => hS) hUnitFamilyNondeg hUV (fun _ => hNewEstimate) hBoxSumCondition hBlockEstimate.2.2.2.2.2 hBoxSumFixed
  have hsum : E.combinedOutput (fun _ : Unit => Θ (matrixBlock k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁) := by
    simp [ZeroDensityData2.combinedOutput, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end ZetaTheory.PairedSumDecoupling.CrossTermGram.KappaBounds

end
