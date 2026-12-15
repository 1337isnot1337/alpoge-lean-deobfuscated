/- Reading edition
Constructs random upper coordinate translations, proves independence from the merged lower
coordinate, and obtains a lower bound for the corresponding Gram pairing.
-/

module
public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Zeta.B.BasicNormBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.LocalGluedComparison.UpperMergedLowGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

namespace RandomUpperShift

theorem one_le_y4 (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
  linarith [(sc.bounded2 P hP).2]

def upperShiftEquiv {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.scaledModuli a Q) ≃ Box (e.scaledModuli a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.scaledModuli a Q (e.up π))))

theorem upper_shift_equiv_apply_up {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.scaledModuli a Q)) :
    upperShiftEquiv e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.scaledModuli a Q (e.up π))) := by
  simp [upperShiftEquiv]

theorem upper_shift_nondegenerate_and_indep {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.scaledModuli a Q α)] (π : Pl)
    {X : SampleDomain → Box (e.scaledModuli a Q)} (hX : Uniform2 X) {W : SampleDomain → ZMod a} (hIndepWX : Indep W X) :
    Uniform2 (fun o => upperShiftEquiv e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => upperShiftEquiv e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.shearMatrix hX hIndepWX.symm (upperShiftEquiv e a π)
  exact ⟨(nondegenerate_family_iff.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem shifted_up_indep_merged_low {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.scaledModuli a Q α)]
    (π : Pl) {X : SampleDomain → Box (e.scaledModuli a Q)} (hX : Uniform2 X) {W : SampleDomain → ZMod a} (hW : Uniform2 W) (hIndepWX : Indep W X) :
    Indep (fun o => upperShiftEquiv e a π (W o) (X o) (e.up π)) (fun o => lowerResidueProj e a π (X o)) := by
  classical
  have hqa : e.scaledModuli a Q (e.up π) = a * Q (e.up π) := by simp [PairDecomposition.scaledModuli, PairDecomposition.up]
  have hdvd : a ∣ e.scaledModuli a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have hNonzero : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.scaledModuli a Q) × ZMod a →
      ZMod (e.scaledModuli a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.scaledModuli a Q β))) :=
    fun p => (upperShiftEquiv e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, upper_shift_equiv_apply_up, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.scaledModuli a Q) × ZMod a) = Fintype.card
      (ZMod (e.scaledModuli a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.scaledModuli a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have hPairXWNondegenerate : Uniform2 (pair2 X W) := nondegenerate_pair_iff.2 ⟨hX, hW, hIndepWX.symm⟩
  have hΨ : Uniform2 (pair2 (fun o => upperShiftEquiv e a π (W o) (X o) (e.up π))
      (pair2 (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    Locality.nondegenerate_comp_equiv hPairXWNondegenerate Ψ
  refine (nondegenerate_pair_iff.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, hNonzero⟩
  have hUpValModEq : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [lowerResidueProj, PairDecomposition.recoveredLowerValue]
  rw [hlo, hUpValModEq]

end RandomUpperShift

theorem upper_merged_low_gram_lower_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2) (hT : PrimePowerApproximation.isAdmissible2 sc) (hlo : 3 ≤ sc.lo)
    (hQGrowth : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α))
    (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) (X : SampleDomain → Box (e.scaledModuli a Q)) (hX : Uniform2 X) (π : Pl) :
    -(50 * sc.e * norm2 ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o)))) ≤
      pairing2 ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π)))
        ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := hCompatible5.1; omega⟩
  have hCoordNondegenerate : ∀ α, Uniform2 fun o => X o α := (nondegenerate_family_iff.1 hX).1
  have hqa : e.scaledModuli a Q (e.up π) = a * Q (e.up π) := by simp [PairDecomposition.scaledModuli, PairDecomposition.up]
  obtain ⟨W, hW2, hIndepWX⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ZMod a) hX.1
  have hLocW : Loc W := hW2.1
  obtain ⟨hReducedLeft, hReducedRight⟩ := RandomUpperShift.upper_shift_nondegenerate_and_indep π hX hIndepWX
  have hReducedNondeg := RandomUpperShift.shifted_up_indep_merged_low π hX hW2 hIndepWX
  have hTransformedNondegenerate : Uniform2 fun o => lowerResidueProj e a π (X o) := nondegenerate_comp_balanced (lower_residue_proj_balanced e hCompatible5 π) X hX
  have hUpDeterminedByX : determinedBy (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have hMapDetermined : determinedBy (fun o => lowerResidueProj e a π (X o)) X := fun ω ω' h => congrArg (fun x => lowerResidueProj e a π x) h
  have hUpYFixedByX : Invariant2 X ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.fix _ (hCoordNondegenerate _)).mono hUpDeterminedByX
  have hTransformedYFixed : Invariant2 (fun o => lowerResidueProj e a π (X o)) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) :=
    (hVanishing π).toRationalApproximantFamily.toStructuralData.fix _ hTransformedNondegenerate
  have hLiftFixed : Invariant2 (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toRationalApproximantFamily.toStructuralData.fix _ hReducedLeft
  have hLiftInPolar : InFixedPolar ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) :=
    polar_of_mean_zero_of_dimensionProduct w.A.prod ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.mean _ hReducedLeft)
  have hPartitionInFixedPolar : InFixedPolar (partitionValue w.A.toEquivariantModel W) := polar_partitionElement hLocW
  have hPartitionFixedByW : Invariant2 W (partitionValue w.A.toEquivariantModel W) := partitionElement_fixedByStabilizer hLocW
  have hIndepAux := DigitPartitionGeometry.gram_box_of_indep hIndepWX hPartitionInFixedPolar hPartitionFixedByW hUpYFixedByX (hTransformedYFixed.mono hMapDetermined)
  have hTransformedGram : pairing2 ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π)))
      ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) = 0 := by
    have := DigitPartitionGeometry.gram_box_of_indep hReducedNondeg hLiftInPolar hLiftFixed (AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _) hTransformedYFixed
    simpa only [box_zero, gram_zero_left4] using this
  have hPartitionGramZero : pairing2 (partitionValue w.A.toEquivariantModel W) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) = 0 := by
    have := DigitPartitionGeometry.gram_box_of_indep (hIndepWX.mono (fun _ _ h => h) hMapDetermined) hPartitionInFixedPolar hPartitionFixedByW (AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _) hTransformedYFixed
    simpa only [box_zero, gram_zero_left4] using this
  have hInnerBox2 := inner_box_left_of_compatible ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o)))
    ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π)))
    (partitionValue w.A.toEquivariantModel W)
  rw [inner_comm _ ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y _), inner_comm _ (partitionValue w.A.toEquivariantModel W), hTransformedGram, hPartitionGramZero,
    inner_comm] at hInnerBox2
  have hpr : prob (fun o => lift2 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * lift2 (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, lift2 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * lift2 (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.scaledModuli a Q (e.up π) - 1 : ℕ)) : ZMod (e.scaledModuli a Q (e.up π))) := by
      intro o ho
      by_contra hNonzero
      apply ho
      have hValLtWidth := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.scaledModuli a Q (e.up π) - 1 := fun h => hNonzero (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have haLeAuxWidth : a ≤ e.scaledModuli a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.scaledModuli a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.scaledModuli a Q (e.up π) := by omega
      have hLiftVal2 : (RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [RandomUpperShift.upper_shift_equiv_apply_up, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [lift2, hLiftVal2]
      push_cast
      ring
    calc _ ≤ prob (fun o => X o (e.up π) = (((e.scaledModuli a Q (e.up π) - 1 : ℕ)) : ZMod (e.scaledModuli a Q (e.up π)))) :=
          FiniteProbability.prob_mono hsub
      _ = 1 / Fintype.card (ZMod (e.scaledModuli a Q (e.up π))) := (hCoordNondegenerate _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have hAuxWidthPos : (0 : ℝ) < e.scaledModuli a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have hatAtUp := (J' (e.up π)).hat
        have hOneLeYPowN : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (RandomUpperShift.one_le_y4 sc)
        rw [div_le_div_iff₀ hAuxWidthPos (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) hLocW hcard hReducedLeft hReducedRight (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (hCoordNondegenerate _) hpr
  have hA : 0 ≤ pairing2 (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := by linarith [hInnerBox2]
  have hB : pairing2 (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) - pairing2 ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) ≤
      dist (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) * norm2 ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := by
    have h5 : pairing2 (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) = pairing2 ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := by
      rw [box_comm]; exact hIndepAux
    have hq := inner_four_point_le (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) 0
    rw [inner_zero_right2, inner_zero_right2, h5] at hq
    have hDistZeroEqNorm : dist ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) 0 = norm2 ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := rfl
    rw [hDistZeroEqNorm] at hq
    linarith
  have hC : dist (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => RandomUpperShift.upperShiftEquiv e a π (W o) (X o) (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) ⊞₂ (partitionValue w.A.toEquivariantModel W)) * norm2 ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) ≤ 50 * sc.e * norm2 ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (normOf_nonneg _)
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.LocalGluedComparison.UpperMergedLowGram
