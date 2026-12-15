/- Reading edition
Combines per-place distance bounds through finite cone sums to control the approximation
between reweighted glued and stacked families.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.R.RegroupingStackedAndGluedFamilies
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.GluedApproximationAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests ZetaTheory.PairedBoxDecomposition

theorem dist_finset_box_sum_le2 {w : ZeroEstimates.Setup2} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (coneSum s u) (coneSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_box_sum_sum_type2 {w : ZeroEstimates.Setup2} {Pl Rest : Type} [Fintype Pl] [Fintype Rest] {K : Set w.A.M.F}
    (hK : FlatSubcone K) (x : Pl → w.A.M.F) (y : Rest → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    coneSum Finset.univ (Sum.elim x y) = coneSum Finset.univ x ⊞₂ coneSum Finset.univ y := by
  have hxK : coneSum Finset.univ x ∈ K := ZeroEstimates.boxSum_mem hK _ fun π _ => hx π
  have hBoxSumMemK : coneSum Finset.univ y ∈ K := ZeroEstimates.boxSum_mem hK _ fun i _ => hy i
  have h2 := cone_sum_fin_two ![coneSum Finset.univ x, coneSum Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.cone_sum_eq_of_inner_sum_eq (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact hBoxSumMemK
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [DigitPartitionGeometry.gram_finset_box_sum hK hz fun π _ => hx π, DigitPartitionGeometry.gram_finset_box_sum hK hz fun i _ => hy i]

def upperAndRestIndex {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ) : Pl ⊕ Rest → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem glued_stack_approx_of_local_bounds {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)]
    (hCompatible5 : e.AdmissibleScale a Q) (J' : ∀ α, StructuralData w (ZMod (e.scaledModuli a Q α))) (hVanishing : ∀ π, StructuralData w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : SampleDomain → Box (e.scaledModuli a Q), Uniform2 X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (hVanishing π).Y (fun o => lowerResidueProj e a π (X o))) ⊞₂
          partitionValue w.A.toEquivariantModel (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))) ≤ e₁) :
    ControlledApprox (reweight 1 e.nonLowerPart (gluedFamily e hCompatible5 J' hVanishing)) (reweight 1 e.nonLowerPart (StructuralData.stack J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (nondegenerate_family_iff (E := fun α o => X o α)).mp hX
  have hXCoordNondeg : ∀ α, Uniform2 fun o => X o α := hU.1
  have hG : Uniform2 fun o => splitBox e (e.scaledModuli a Q) (X o) := Locality.nondegenerate_comp_equiv hX (boxBlockEquiv e (e.scaledModuli a Q))
  have hB := (nondegenerate_family_iff (E := fun β o => splitBox e (e.scaledModuli a Q) (X o) β)).mp hG
  set Z : ∀ β, SampleDomain → SignedDigitExpansion e (e.scaledModuli a Q) β := fun β o => splitBox e (e.scaledModuli a Q) (X o) β with blockMatrix
  have hZMutuallyIndep : mutuallyIndep Z := hB.2
  have hUpDeterminedByZ : ∀ π, determinedBy (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have hLoDetermined : ∀ π, determinedBy (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have hProdDetermined : ∀ π, determinedBy (fun o => lowerResidueProj e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := hUpDeterminedByZ π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := hLoDetermined π ω ω' hω
    simp only [lowerResidueProj, PairDecomposition.recoveredLowerValue, h1, h2]
  have fId : ∀ i, determinedBy (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with huEq
  set planeOutputs : Pl → w.A.M.F := fun π => (hVanishing π).Y fun o => lowerResidueProj e a π (X o) with hShiftedVertexDef
  have hUFixed : ∀ α, Invariant2 (fun o => X o α) (u α) := fun α => (J' α).fix _ (hXCoordNondeg α)
  have hum : ∀ α, (u α).mean2 = 0 := fun α => (J' α).mean _ (hXCoordNondeg α)
  have hPlaneNondeg : ∀ π, Uniform2 fun o => lowerResidueProj e a π (X o) := fun π =>
    nondegenerate_comp_balanced (lower_residue_proj_balanced e hCompatible5 π) X hX
  have hPlaneOutputFixed : ∀ π, Invariant2 (fun o => lowerResidueProj e a π (X o)) (planeOutputs π) := fun π => (hVanishing π).fix _ (hPlaneNondeg π)
  set fr : Pl ⊕ Rest → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ planeOutputs π) (fun i => u (e (Sum.inr i)))
    with hDecomp18
  set pr : Pl ⊕ Rest → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with hSetDef2
  have hfr : ∀ β, (fr β).mean2 = 0 ∧ Invariant2 (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (comap2 (proj (e.up π)) (proj_balanced _) (J' (e.up π)))
          (comap2 (lowerResidueProj e a π) (lower_residue_proj_balanced e hCompatible5 π) (hVanishing π))).mean X hX,
        (stabilizer_fixed_closed_subcone _).1.box _ ((hUFixed _).mono (hUpDeterminedByZ π)) _ ((hPlaneOutputFixed π).mono (hProdDetermined π))⟩
    · exact ⟨hum _, (hUFixed _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).mean2 = 0 ∧ Invariant2 (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (comap2 (proj (e.up π)) (proj_balanced _) (J' (e.up π)))
          (comap2 (proj (e.lo π)) (proj_balanced _) (J' (e.lo π)))).mean X hX,
        (stabilizer_fixed_closed_subcone _).1.box _ ((hUFixed _).mono (hUpDeterminedByZ π)) _ ((hUFixed _).mono (hLoDetermined π))⟩
    · exact ⟨hum _, (hUFixed _).mono (fId i)⟩
  have hUpNotMem : ∀ π, ¬ e.isLower (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [PairDecomposition.lo, PairDecomposition.up] at hπ'
  have hInrNotMem : ∀ i, ¬ e.isLower (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [PairDecomposition.lo] at hπ'
  have hLoMemRange : ∀ π, e.isLower (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, SampleDomain → ZMod (e.scaledModuli a Q (upperAndRestIndex e β)) := fun β o => X o (upperAndRestIndex e β) with hVDef
  have hLocV : ∀ β, Loc (V β) := fun β => hU.2.1 (upperAndRestIndex e β)
  have hVDeterminedByZ : ∀ β, determinedBy (V β) (Z β) := by
    rintro (π | i)
    · exact hUpDeterminedByZ π
    · exact fId i
  have hVMutuallyIndep : mutuallyIndep V := mutuallyIndep.of_determinedBy hZMutuallyIndep hVDeterminedByZ
  set partitionTerms : Pl ⊕ Rest → w.A.M.F := fun β => partitionValue w.A.toEquivariantModel (V β) with hPartitionDef3
  have hTermsZeroAndFixed : ∀ β, (partitionTerms β).mean2 = 0 ∧ Invariant2 (Z β) (partitionTerms β) := fun β =>
    ⟨firstMoment_partitionElement w.A.toEquivariantModel (hLocV β), (partitionElement_fixedByStabilizer (hLocV β)).mono (hVDeterminedByZ β)⟩
  have hPartitionEqV : partitionValue w.A.toEquivariantModel (fun o => e.nonLowerPart (X o)) = partitionValue w.A.toEquivariantModel (fun o β => V β o) := by
    refine ConeBounds.partition_eq_of_mutual_determination (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.nonLowerPart (X ω) (e.up π) = e.nonLowerPart (X ω') (e.up π)
          simp only [PairDecomposition.nonLowerPart, if_neg (hUpNotMem π)]
          exact congrFun hω (Sum.inl π)
        · show e.nonLowerPart (X ω) (e.lo π) = e.nonLowerPart (X ω') (e.lo π)
          simp only [PairDecomposition.nonLowerPart, if_pos (hLoMemRange π)]
      · show e.nonLowerPart (X ω) (e (Sum.inr i)) = e.nonLowerPart (X ω') (e (Sum.inr i))
        simp only [PairDecomposition.nonLowerPart, if_neg (hInrNotMem i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [PairDecomposition.nonLowerPart, if_neg (hUpNotMem π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [PairDecomposition.nonLowerPart, if_neg (hInrNotMem i)] at h1
        exact h1
  have hPartitionEqSum : partitionValue w.A.toEquivariantModel (fun o β => V β o) = coneSum Finset.univ partitionTerms := (finset_box_sum_partition_eq_joint w.A hVMutuallyIndep hLocV).symm
  have hframe : (gluedFamily e hCompatible5 J' hVanishing).Y X = coneSum Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hZMutuallyIndep (x := fr) fun β => ⟨polar_of_firstMoment_eq_zero (hfr β).1, (hfr β).2⟩
    rw [hDecomp18, finset_box_sum_sum_type2 hK (fun π => u (e.up π) ⊞₂ planeOutputs π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (sumFamilies _).Y X ⊞₂ (sumFamilies _).Y X = _
    rw [sumFamilies_Y_eq_box_sum, sumFamilies_Y_eq_box_sum]
    rfl
  have hYEqSum : (StructuralData.stack J').Y X = coneSum Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hU.2 (x := u) fun α => ⟨polar_of_firstMoment_eq_zero (hum α), hUFixed α⟩
    show coneSum Finset.univ u = _
    refine hK.cone_sum_eq_of_inner_sum_eq (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (splitPowerCoordinates hZMutuallyIndep hfr hTermsZeroAndFixed).1
  have r2 := (splitPowerCoordinates hZMutuallyIndep hpr hTermsZeroAndFixed).1
  show dist ((gluedFamily e hCompatible5 J' hVanishing).Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => e.nonLowerPart (X o)))
      ((StructuralData.stack J').Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => e.nonLowerPart (X o))) ≤ _
  rw [one_smul, hPartitionEqV, hPartitionEqSum, hframe, hYEqSum, r1, r2]
  refine (dist_finset_box_sum_le2 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ pl2 : Pl, e₁ + ∑ _i : Rest, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.GluedApproximationAssembly
