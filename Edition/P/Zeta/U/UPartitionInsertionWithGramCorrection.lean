/- Reading edition
Separates one U coordinate from the remaining data. It proves zero moments and Gram
pairing preservation for the corrected partition sum, then bounds the B evaluation from
below after inserting the weighted U partition sum, up to an inverse power error.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.G.GramReductionBoxSumPreservation
public import P.Zeta.N.NormalizedPartitionSumNormBounds
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.A.AugmentedDescentBusemannEquality
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.UPartitionInsertion
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UPartitionGramCorrection

variable {E : ZeroDensityData2 L}

theorem nondegenerate_residual_digit_pair2 (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.ModularCascade.castMod (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem nondegenerate_initial_x (F : E.DescentStepData) : Uniform2 (F.X.X 0) := by
  have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have h1 := Uniform2.toPaired (Uniform2.snd h)
  exact (nondegenerate_family_iff.1 h1).1 ⟨0, by omega⟩

def residualsAndOtherU (F : E.DescentStepData) (k : Fin F.S.r) :=
  pair2 (fun ω (j : Fin F.S.r) => residualDigit F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem nondegenerate_u_and_remaining_data (F : E.DescentStepData) (k : Fin F.S.r) : Uniform2 (pair2 (fun ω => F.X.U ω k) (residualsAndOtherU F k)) := by
  have hU := nondegenerate_residual_digit_pair2 F
  have key := DigitPartitions.nondegenerate_comp_bijective hU
    (f := fun x : ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem residual_determined_by_remaining_data (F : E.DescentStepData) (k j : Fin F.S.r) : determinedBy (residualDigit F j) (residualsAndOtherU F k) := by
  intro ω ω' h
  simp only [residualsAndOtherU, pair2, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem other_u_determined_by_remaining_data (F : E.DescentStepData) {j k : Fin F.S.r} (hj : j ≠ k) :
    determinedBy (fun ω => F.X.U ω j) (residualsAndOtherU F k) := by
  intro ω ω' h
  simp only [residualsAndOtherU, pair2, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev initialNodeLabel (F : E.DescentStepData) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • partitionValue E.w.W fun ω => F.X.U ω j

abbrev correctedUPartitionSum (F : E.DescentStepData) : E.w.W.M.F :=
  E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun _ => F.S.sizeBound3) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • differencePartitionSum F

theorem scaled_u_sum_eq_box_sum (F : E.DescentStepData) : E.A⁻¹ • auxPartitionSum F = coneSum Finset.univ (initialNodeLabel F) := by
  unfold auxPartitionSum
  rw [ZeroEstimates.smul_box_sum]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem scale_pos5 (E : ZeroDensityData2 L) : 0 < E.A := by
  unfold ZeroDensityData2.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.betaPos (by linarith [E.hundred_le]))

theorem zero_moments_and_gram_preserved (F : E.DescentStepData) (hr : F.S.r ≠ 0) :
    F.B.mean2 = 0 ∧ (correctedUPartitionSum F).mean2 = 0 ∧ (E.A⁻¹ • auxPartitionSum F).mean2 = 0 ∧
      pairing2 (E.S.reduce2 (correctedUPartitionSum F)) (E.S.reduce2 (E.A⁻¹ • auxPartitionSum F)) = pairing2 (correctedUPartitionSum F) (E.A⁻¹ • auxPartitionSum F) := by
  have hP := nondegenerate_residual_digit_pair2 F
  have hZU : ∀ j : Fin F.S.r, Uniform2 fun ω => (residualDigit F j ω, F.X.U ω j) := fun j => (nondegenerate_family_iff.1 hP).1 j
  have hLocComp : ∀ j : Fin F.S.r, Loc (residualDigit F j) := fun j => (Uniform2.toPaired (hZU j)).1
  have hUUniform : ∀ j : Fin F.S.r, Uniform2 fun ω => F.X.U ω j := fun j => Uniform2.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (hUUniform j).1
  have hInitialUniform := nondegenerate_initial_x F
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hBN : InFixedPolar F.B := E.ℛ.outputNode (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hInitialUniform
  have hPolarBoxOps := Ext.polar_weighted_box E.w.toExt
  have hPolarSet : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} := ⟨by
      have h0 := polar_partitionElement (W := E.w.W)
        (Loc.of_determined (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
      rwa [partitionElement_const] at h0, fun c x hx => hPolarBoxOps.2.2 c x hx, fun x hx y hy => hPolarBoxOps.2.1 x y hx hy⟩
  have hShiftChainEach : ∀ j : Fin F.S.r, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hTermsInFixedPolar : ∀ j : Fin F.S.r, InFixedPolar (E.ℛ.evalOrZero (F.e j) F.S.sizeBound3 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.outputNode _ (hShiftChainEach j) F.hUpperAdmissible (hUUniform j)
  have hUFixesTerms : ∀ j : Fin F.S.r, Invariant2 (fun ω => F.X.U ω j) (E.ℛ.evalOrZero (F.e j) F.S.sizeBound3 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (hShiftChainEach j) F.hUpperAdmissible (hUUniform j)
  have hBoxPolar : InFixedPolar (correctedUPartitionSum F) :=
    hPolarSet.box _ (hPolarSet.coneSum fun j _ => hTermsInFixedPolar j) _
      (hPolarSet.smul _ _ (hPolarSet.coneSum fun j _ => hPolarSet.smul _ _ (polar_partitionElement (hLocComp j))))
  have hScaledPolar : InFixedPolar (E.A⁻¹ • auxPartitionSum F) :=
    hPolarSet.smul _ _ (hPolarSet.coneSum fun j _ => hPolarSet.smul _ _ (polar_partitionElement (hLU j)))
  refine ⟨hBN.mean2, hBoxPolar.mean2, hScaledPolar.mean2, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (initialNodeLabel F i) ∧ Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u' ∧
      Filtration2.IsOpposite (initialNodeLabel F i) u' ∧ Filtration2.CancelsOnSteps (initialNodeLabel F i) u' (correctedUPartitionSum F) ∧
      ∀ j ∈ Finset.univ, Filtration2.CancelsOnSteps (initialNodeLabel F i) u' (initialNodeLabel F j) := by
    intro i
    obtain ⟨u', hu', hUpperTail, hGrading, hTails⟩ :=
      ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) (nondegenerate_u_and_remaining_data F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have hPolarIff := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) (residualsAndOtherU F i)).1
    have hK : IsBoxCone {y : E.w.W.M.F | Filtration2.CancelsOnSteps (initialNodeLabel F i) u' y} :=
      ⟨hTails 0 hPolarSet.zero hPolarIff.zero, fun c x hx => hUpperTail.compatible_smul hx c,
        fun x hx y hy => hUpperTail.compatible_box hx hy⟩
    refine ⟨u', Quantitative2.InAdaptedPathRange.smul (Quantitative2.partition_element_output (hLU i)) _, hu', hUpperTail, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.coneSum fun j _ => ?_) _ (hK.smul _ _ (hK.coneSum fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact hGrading _ (hUFixesTerms j)
        · exact hTails _ (hTermsInFixedPolar j) (Invariant2.mono (hUFixesTerms j) (other_u_determined_by_remaining_data F hj))
      · exact hTails _ (hPolarSet.smul _ _ (polar_partitionElement (hLocComp j)))
          (hPolarIff.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hLocComp j)) (residual_determined_by_remaining_data F i j)))
    · by_cases hj : j = i
      · subst hj; exact hUpperTail.compatible_left
      · exact hTails _ (hPolarSet.smul _ _ (polar_partitionElement (hLU j)))
          (hPolarIff.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hLU j)) (other_u_determined_by_remaining_data F hj)))
  choose u' hu' using hgr
  rw [scaled_u_sum_eq_box_sum F]
  exact ZetaTheory.ImportedHeightTransferSite.GramBoxSumPreservation.gram_reduce_finsetBoxSum_eq E.S Finset.univ (initialNodeLabel F) u' (correctedUPartitionSum F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end UPartitionGramCorrection

theorem b_add_u_partitions_ge_with_gram (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F)) + pairing2 F.B (DiscretizationSteps.auxPartitionSum F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.nu2 ((DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F) ⊞₂ DiscretizationSteps.auxPartitionSum F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := FrameNormBounds.norm_le_of_boundedBy (L := L)
  obtain ⟨k', c2, hR⟩ := busemann_nu_box_add_ge (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have hZGe100 : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hBetaNonneg : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.betaPos
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : DiscretizationSteps.auxPartitionSum F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [DiscretizationSteps.auxPartitionSum, coneSum, Finset.univ_eq_empty]
    rw [h0, box_zero, inner_zero_right2]
    linarith
  obtain ⟨witnessData, nu, hNuSpec⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨hBMeanZero, mu, hScaledMeanZero, hPairingPreserved⟩ := UPartitionGramCorrection.zero_moments_and_gram_preserved F hr
  have hA := UPartitionGramCorrection.scale_pos5 E
  have hSmulInv : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F = E.A • UPartitionGramCorrection.correctedUPartitionSum F := by
    unfold DiscretizationSteps.hU8
    rw [UPartitionGramCorrection.correctedUPartitionSum, smul_box, hSmulInv]
  have hBoxAssoc : (DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F) ⊞₂ DiscretizationSteps.auxPartitionSum F =
      E.A • (UPartitionGramCorrection.correctedUPartitionSum F ⊞₂ E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) := by
    rw [smul_box, ← ex, hSmulInv]
  have hGramScale : pairing2 F.B (DiscretizationSteps.auxPartitionSum F) = (E.A : ℝ) * pairing2 F.B (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) := by
    rw [MetricCone2.inner_smul_right2, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have hGramDiff : pairing2 (E.S.reduce2 (UPartitionGramCorrection.correctedUPartitionSum F)) (E.S.reduce2 (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F)) -
      pairing2 (UPartitionGramCorrection.correctedUPartitionSum F) (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) ≤ (E.Z ^ k')⁻¹ := by
    rw [hPairingPreserved, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (UPartitionGramCorrection.correctedUPartitionSum F) (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) hBMeanZero mu hScaledMeanZero witnessData nu
    hNuSpec hGramDiff
  rw [hBoxAssoc, ex, hGramScale]
  exact h

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.UPartitionInsertion

end
