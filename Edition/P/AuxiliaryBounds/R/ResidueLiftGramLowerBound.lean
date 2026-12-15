/- Reading edition
Uses band approximant existence to bound the Gram pairing of a reduced extension with each
residue lift from below by its band weight minus T⁻⁴.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.AuxiliaryBounds.A.AdmissibleModulusSelection
public import P.ZeroEstimates.D.DependentModulusUpdates
public import P.AuxiliaryBounds.B.BandApproximantExistence
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.AuxiliaryBounds.I.IndependentResidueComplement
public import P.AuxiliaryBounds.I.IndicatorProfileWeightBound
public import P.AuxiliaryBounds.B.BlockStepCancellation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem local_off_block_of_determined_by {Γ Δ : Type} {B : SignedDigitExpansion} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : B.isLocalOffBlock Z) (h' : determinedBy Z' Z) :
    B.isLocalOffBlock Z' :=
  ⟨h.1.of_determined h', fun a b hab => h' a b (h.2 hab)⟩

theorem swapped_pair_determined_by_pair {Γ Δ : Type} (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy (pair2 Z' Z) (pair2 Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [pair2, h1, h2]

theorem gram_residue_lift_ge_band_weight (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsAdmissibleExtension N), (∀ α, K.IsAdmissibleModulus4 (N α)) →
    ∀ coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α), Uniform2 (fun o α => coordFamily2 α o) → ∀ α : κ,
      totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - sc.T ^ (-4 : ℤ) ≤
        pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (partitionValue (w.A.res p.1.P) (residueLiftMap p (coordFamily2 α))) := by
  obtain ⟨c₀, hc₀⟩ := exists_indep_coordinate_replacement hH
  refine ⟨max c₀ 1, fun c hc cF w sc g cardBound σ p κ _ _ K N _ hN hValid coordFamily2 hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.toLocalExpansionData.isDense
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := ModulusSelection3.exists_admissible_moduli_chain K (le_trans (le_max_right _ _) hc) (hValid α)
    (by linarith [sc.scale_basic_bounds.1])
  obtain ⟨hNondeg, hOu, hIndepOthers⟩ := nondegenerate_pair_iff.mp (ModulusSelection3.nondegenerate_split_family α hL)
  obtain ⟨m, R, hEachNondegenerate, hRSpec, hRRelation, hm⟩ := exists_independent_residue_complement K hΓ (hValid α) hNondeg
  have hPairDetermined : determinedBy (pair2 (residueLiftMap p (coordFamily2 α)) R) (coordFamily2 α) := fun a b h => by
    have h' : Setoid.ker (coordFamily2 α) a b := h
    rw [← hRRelation] at h'
    exact h'
  have hComponentDetermined : determinedBy (residueLiftMap p (coordFamily2 α)) (coordFamily2 α) := fun a b h => congrArg Prod.fst (hPairDetermined a b h)
  have hRDetermined : determinedBy R (coordFamily2 α) := fun a b h => congrArg Prod.snd (hPairDetermined a b h)
  have hPairIndepOthers : Indep (pair2 (residueLiftMap p (coordFamily2 α)) R) (fun o (β : {β // β ≠ α}) => coordFamily2 β o) :=
    hIndepOthers.mono hPairDetermined (fun _ _ h => h)
  have h2 := (Indep.box_assoc2 (hPairIndepOthers.symm.mono (fun _ _ h => h) (swapped_pair_determined_by_pair _ _)) hRSpec.symm).1
  have hComponentIndep : Indep (residueLiftMap p (coordFamily2 α)) (fun o => (R o, fun β : {β // β ≠ α} => coordFamily2 β o)) :=
    h2.symm.mono (fun _ _ h => h) (swapped_pair_determined_by_pair _ _)
  obtain ⟨L₀, hLiftNondeg, hLiftAux, hLiftSpec, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g cardBound σ p κ K α N hN hValid coordFamily2 hL R hEachNondegenerate.1 hComponentIndep
  have hRIndepOthers : Indep R (fun o (β : {β // β ≠ α}) => coordFamily2 β o) := hIndepOthers.mono hRDetermined (fun _ _ h => h)
  have hBlockIndep := (Indep.box_assoc2 hLiftSpec hRIndepOthers).2
  obtain ⟨blockRepresentative, hDigitsOn, hOffBlock⟩ := Uniform2.exists_representative_of_blocks hEachNondegenerate hBlockIndep
  have hLiftIndepOthers : Indep L₀ (fun o (β : {β // β ≠ α}) => coordFamily2 β o) :=
    hLiftSpec.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : Uniform2 (fun o β => Function.update coordFamily2 α L₀ β o) :=
    ModulusSelection3.nondegenerate_update_of_injective coordFamily2 α (nondegenerate_pair_iff.mpr ⟨hLiftNondeg, hOu, hLiftIndepOthers⟩)
  have hUpdatedFamilySpec : blockRepresentative.isLocalOffBlock (fun o β => Function.update coordFamily2 α L₀ β o) := local_off_block_of_determined_by hOffBlock (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), coordFamily2 β a = coordFamily2 β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨updatedRepresentative, hUpdatedRepresentative⟩ := combined_cancels_and_gram_zero K N hN (Function.update coordFamily2 α L₀) hU' blockRepresentative hUpdatedFamilySpec
  obtain ⟨originalRepresentative, hOriginalDigitsOn, hOriginalOffBlock⟩ := Uniform2.exists_representative_of_blocks hNondeg hIndepOthers
  have hMainApply := cancels_on_steps_combined_of_block K N hN coordFamily2 hL α originalRepresentative hOriginalDigitsOn hOriginalOffBlock
  have hTopEqPartition : blockRepresentative.top w.W = partitionValue w.W R := by unfold SignedDigitExpansion.top partitionValue; rw [hDigitsOn]
  have hTopEqPartAlpha : originalRepresentative.top w.W = partitionValue w.W (coordFamily2 α) := by unfold SignedDigitExpansion.top partitionValue; rw [hOriginalDigitsOn]
  have hLocReduced : Loc (residueLiftMap p (coordFamily2 α)) := hNondeg.1.of_determined hComponentDetermined
  have hPartitionSplit : partitionValue w.W (coordFamily2 α) = partitionValue w.W (residueLiftMap p (coordFamily2 α)) ⊞₂ blockRepresentative.top w.W := by
    rw [hTopEqPartition, ← (partitionElement_pair_of_indep (W := w.W) hRSpec).1]
    unfold partitionValue
    rw [hRRelation]
  have hFamilyProp : determinedBy (residueLiftMap p (coordFamily2 α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => coordFamily2 β o)) := by
    rw [← hLiftAux]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [residueLiftMap, Setup2.galoisIntegerLift, h1]
  have hReducedProp : blockRepresentative.isLocalOffBlock (residueLiftMap p (coordFamily2 α)) := local_off_block_of_determined_by hOffBlock hFamilyProp
  have hCancelsReduced : Filtration2.CancelsOnSteps (blockRepresentative.top w.W) (blockRepresentative.neg2 w.W) (partitionValue w.W (residueLiftMap p (coordFamily2 α))) :=
    (orthogonality_of_coordinate_separation2 w.toLocalExpansionData blockRepresentative (InAdaptedPathRange.outputNode (partition_element_output hLocReduced)) (Invariant2.agreeOff (partitionElement_fixedByStabilizer hLocReduced) hReducedProp)).1
  have hCancelsTop : Filtration2.CancelsOnSteps (blockRepresentative.top w.W) (blockRepresentative.neg2 w.W) (blockRepresentative.top w.W) := by
    have hon := DigitPartitions.on_of_fixed (W := w.W) hDigitsOn (partitionElement_fixedByStabilizer hEachNondegenerate.1)
    rw [← hTopEqPartition] at hon
    exact cancelsOnSteps_of_on2 w.toLocalExpansionData blockRepresentative hon
  have hCancelsAlpha : Filtration2.CancelsOnSteps (blockRepresentative.top w.W) (blockRepresentative.neg2 w.W) (partitionValue w.W (coordFamily2 α)) := by
    rw [hPartitionSplit]
    exact cancelsOnSteps_add w.toLocalExpansionData blockRepresentative hCancelsReduced hCancelsTop
  have hNegProp := top_neg_isOpposite w.toLocalExpansionData blockRepresentative
  have hAddNegEq : partitionValue w.W (coordFamily2 α) ⊞₂ blockRepresentative.neg2 w.W = partitionValue w.W (residueLiftMap p (coordFamily2 α)) := by
    rw [hPartitionSplit]
    exact hNegProp.box_opposite_cancel hCancelsReduced
  have hrR : Filtration2.IsOpposite (w.restrictValue p (blockRepresentative.neg2 w.W)) (w.restrictValue p (blockRepresentative.top w.W)) := by
    have h := reduce_smul_top_neg_opposite w.toLocalExpansionData p blockRepresentative 1
    simp only [one_smul] at h
    exact h.symm
  have hNegMem : InAdaptedPathRange w.toLocalExpansionData (blockRepresentative.neg2 w.W) := block_neg_output blockRepresentative
  have hTopMem : InAdaptedPathRange w.toLocalExpansionData (blockRepresentative.top w.W) := by rw [hTopEqPartition]; exact partition_element_output hEachNondegenerate.1
  have hNegAddTop : blockRepresentative.neg2 w.W ⊞₂ blockRepresentative.top w.W = 0 := DigitPartitions.neg_box_top2 blockRepresentative
  obtain ⟨-, -, hStepThird⟩ := reduce_preserves_cancel_gram_box w.toLocalExpansionData p hNegMem hTopMem hNegProp.symm hNegAddTop hCancelsAlpha.symm hrR
  have hPartitionRes : partitionValue (w.A.res p.1.P) (residueLiftMap p (coordFamily2 α)) =
      w.restrictValue p (partitionValue w.W (coordFamily2 α)) ⊞₂ w.restrictValue p (blockRepresentative.neg2 w.W) := by
    rw [← reduce_partitionElement w.toLocalExpansionData p hLocReduced, ← hAddNegEq, hStepThird]
  have hTopAddNeg : originalRepresentative.top w.W ⊞₂ originalRepresentative.neg2 w.W = 0 := by rw [box_comm]; exact DigitPartitions.neg_box_top2 originalRepresentative
  have hTopMem2 : InAdaptedPathRange w.toLocalExpansionData (originalRepresentative.top w.W) := by rw [hTopEqPartAlpha]; exact partition_element_output hNondeg.1
  have hReducedPair : Filtration2.IsOpposite (w.restrictValue p (originalRepresentative.top w.W)) (w.restrictValue p (originalRepresentative.neg2 w.W)) := by
    have h := reduce_smul_top_neg_opposite w.toLocalExpansionData p originalRepresentative 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, hStepSecond, -⟩ := reduce_preserves_cancel_gram_box w.toLocalExpansionData p hTopMem2 (block_neg_output originalRepresentative) (top_neg_isOpposite w.toLocalExpansionData originalRepresentative) hTopAddNeg hMainApply hReducedPair
  have hLowerBound : totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - (sc.T ^ 5)⁻¹ ≤
      pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (w.restrictValue p (partitionValue w.W (coordFamily2 α))) := by
    rw [← hTopEqPartAlpha, hStepSecond, hTopEqPartAlpha]
    exact totalWeight_sub_le_gram_partition K N hN coordFamily2 hL α
  obtain ⟨-, hStepSecond2, -⟩ := reduce_preserves_cancel_gram_box w.toLocalExpansionData p hNegMem hTopMem hNegProp.symm hNegAddTop updatedRepresentative.symm hrR
  have hGramZero : pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α L₀))) (w.restrictValue p (blockRepresentative.neg2 w.W)) = 0 := by
    rw [hStepSecond2, inner_comm]
    exact hUpdatedRepresentative
  have hHundredLeT : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.cardBound_ge_hundred (le_self_pow₀ (by linarith [K.cardBound_ge_hundred]) (by norm_num))
  have hCardBoundLeT : cardBound ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.cardBound_ge_hundred]) (by norm_num)
  have hLogMLeT : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ cardBound := (hValid α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have hNormLeT : norm2 (w.restrictValue p (blockRepresentative.neg2 w.W)) ≤ sc.T := by
    rw [reduce_neg4 w.toLocalExpansionData p blockRepresentative, (norm_inner_dist_of_box_eq_zero (SignedDigitExpansion.of_equiv2 (W := w.A.res p.1.P) blockRepresentative)).1]
    have htop : blockRepresentative.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) R := by unfold SignedDigitExpansion.top partitionValue; rw [hDigitsOn]
    have hsq : norm2 (blockRepresentative.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, normFromZero_partitionElement_sq hEachNondegenerate.1, hEachNondegenerate.H, Fintype.card_fin]
      exact hLogMLeT
    have h0 := normOf_nonneg (blockRepresentative.top (w.A.res p.1.P))
    nlinarith
  have hlip := inner_sub_le_norm_mul_dist (w.restrictValue p (blockRepresentative.neg2 w.W)) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α L₀)))
    (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2))
  rw [inner_comm (w.restrictValue p (blockRepresentative.neg2 w.W)) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α L₀))), hGramZero] at hlip
  have hNormDistBound : norm2 (w.restrictValue p (blockRepresentative.neg2 w.W)) *
      dist (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α L₀))) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul hNormLeT hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (w.restrictValue p (blockRepresentative.neg2 w.W)) := by
    rw [inner_comm]
    linarith
  have hTPos : 0 < sc.T := by linarith
  have hZpowNegFour : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hTMulEq : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have hInvFiveEq : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have hInvFourEq : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [hInvFiveEq, hInvFourEq]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [hPartitionRes]
  calc totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - sc.T ^ (-4 : ℤ)
      ≤ (totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [hZpowNegFour, hTMulEq]; linarith
    _ ≤ pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (w.restrictValue p (partitionValue w.W (coordFamily2 α))) +
          pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (w.restrictValue p (blockRepresentative.neg2 w.W)) := add_le_add hLowerBound hb
    _ ≤ _ := inner_box_left_of_compatible _ _ _

end ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
