/- Reading edition
Combines signed digit cancellation, profile extension identities, and reduction estimates
to bound two Gram pairings by their respective base moments plus an explicit error.
-/

module
public import P.AuxiliaryBounds.S.ShiftedModelReductionInvariants
public import P.AuxiliaryBounds.S.SignedDigitCancellationAndGramBounds
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit
public import P.Filtrations.O.OppositePairBoxCompatibility
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.SwapMoments.SwapMomentEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cancels_on_steps_finset_box_sum {K : Type} [Field K] {W : EquivariantModel K} {Ξ targetElement : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  apply Filtration2.IsOpposite.cancels_of_le_either hOpposite6
  have h₁ := sum_inner_le_inner_finset_box_sum Ξ s u
  have h₂ := sum_inner_le_inner_finset_box_sum targetElement s u
  have h₀ : ∑ i ∈ s, (pairing2 Ξ (u i) + pairing2 targetElement (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_comm Ξ, inner_comm targetElement]; exact Filtration2.IsOpposite.admissible_of_choice hOpposite6 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_comm (coneSum s u) Ξ, inner_comm (coneSum s u) targetElement]
  linarith

theorem gram_finset_box_sum_of_cancels {K : Type} [Field K] {W : EquivariantModel K} {Ξ targetElement : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) :
    pairing2 Ξ (coneSum s u) = ∑ i ∈ s, pairing2 Ξ (u i) := by
  have h₁ := sum_inner_le_inner_finset_box_sum Ξ s u
  have h₂ := sum_inner_le_inner_finset_box_sum targetElement s u
  have h₀ : ∑ i ∈ s, (pairing2 Ξ (u i) + pairing2 targetElement (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_comm Ξ, inner_comm targetElement]; exact Filtration2.IsOpposite.admissible_of_choice hOpposite6 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : pairing2 (coneSum s u) Ξ + pairing2 (coneSum s u) targetElement = 0 := Filtration2.IsOpposite.admissible_of_choice hOpposite6 (cancels_on_steps_finset_box_sum hOpposite6 s h)
  rw [inner_comm (coneSum s u) Ξ, inner_comm (coneSum s u) targetElement] at hb
  linarith

theorem cancels_and_gram_eq_part (w : Setup2 L) {sc : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.StructuralData sc ν AlgNumbers a o)
    {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hU : ∀ γ, Uniform2 (X γ)) (z : ν) {B : SignedDigitExpansion} (hB : B.Is (X z))
    (hoff : B.isLocalOffBlock (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.point2 X) ∧ pairing2 (B.neg2 w.W) (Λ.point2 X) = pairing2 (B.neg2 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.isDense
  have hTopNegCompatible : Filtration2.IsOpposite (B.top w.W) (B.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData B
  have hFiltrationParts : ∀ γ, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → pairing2 (B.neg2 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨cancelsOnSteps_of_on2 w.toLocalExpansionData B (DigitPartitions.on_of_fixed hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : PrimeCoordinates.Invariant2 (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := orthogonality_of_coordinate_separation2 w.toLocalExpansionData B (Λ.outputNode _ _ (hU _)) (hfix.agreeOff hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.point2 X) := cancels_on_steps_finset_box_sum hTopNegCompatible _ fun γ _ => (hFiltrationParts γ).1
  refine ⟨hk, ?_⟩
  have hip := gram_finset_box_sum_of_cancels (Filtration2.IsOpposite.symm hTopNegCompatible) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => Filtration2.CancelsOnSteps.symm (hFiltrationParts γ).1
  simp only [Setup2.StructuralData.point2]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (hFiltrationParts γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem reduce_cancels_on_steps_and_gram_neg (w : Setup2 L) (p : Place2 L) {Γ : Type} {Z : SampleDomain → Γ} {B : SignedDigitExpansion} (hB : B.Is Z) {y : w.W.M.F}
    (hk : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) y) :
    Filtration2.CancelsOnSteps (w.restrictValue p (B.top w.W)) (w.restrictValue p (B.neg2 w.W)) (w.restrictValue p y) ∧
      pairing2 (w.restrictValue p y) (w.restrictValue p (B.neg2 w.W)) = pairing2 y (B.neg2 w.W) := by
  have hTopNegCompatible : Filtration2.IsOpposite (B.top w.W) (B.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData B
  have htop : partitionValue w.W Z = B.top w.W := by
    simp only [partitionValue, SignedDigitExpansion.top]
    rw [show Setoid.ker Z = B.coord3 from hB]
  have hpu : InAdaptedPathRange w.toLocalExpansionData (B.top w.W) := htop ▸ partition_element_output (h := w.toLocalExpansionData) (SignedDigitExpansion.Is.compare_of_coordinate_dependence hB)
  have hr := reduce_smul_top_neg_opposite w.toLocalExpansionData p B 1
  simp only [one_smul] at hr
  refine ⟨(reduce_preserves_cancel_gram_box w.toLocalExpansionData p hpu (block_neg_output B) hTopNegCompatible hTopNegCompatible hk hr).1, ?_⟩
  exact (reduce_preserves_cancel_gram_box w.toLocalExpansionData p (block_neg_output B) hpu (Filtration2.IsOpposite.symm hTopNegCompatible) (Filtration2.IsOpposite.symm hTopNegCompatible) (Filtration2.CancelsOnSteps.symm hk)
    (Filtration2.IsOpposite.symm hr)).2.1

theorem exists_digit_expansion_off_block {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, SampleDomain → Γ γ} (hX : Uniform2 (fun o γ => X γ o)) (z : ν) :
    ∃ B : SignedDigitExpansion, B.Is (X z) ∧ B.isLocalOffBlock (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : Uniform2 (pair2 (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.piSplitAt z Γ)
  obtain ⟨hUnit, -, hIntegrable⟩ := nondegenerate_pair_iff.mp hu
  exact Uniform2.exists_representative_of_blocks hUnit hIntegrable

theorem galois_moment_sum_extend_profile (sc : InfiniteDepthScaling) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ weights7) γ = totalWeight5 sc.n (Function.extend pos weights7 0 γ) := by
  unfold Setup2.galoisMomentSum
  rw [Finset.sum_eq_single σ]
  · simp [Setup2.extendProfile]
  · intro τ' _ h
    simp [Setup2.extendProfile, h, totalWeight5]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem injective_update_of_not_mem_range3 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem inv_fifth_pow_le_neg_pow {cardBound T : ℝ} (hT : T = cardBound ^ 30) (hOneLeT5 : 1 ≤ cardBound) : (T ^ 5)⁻¹ ≤ cardBound ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = cardBound ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ hOneLeT5 (by norm_num)

end ZeroEstimates.Field.Quantitative2.LowerBound.SwapMoments.SwapMomentEstimates

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SwapMoments

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem SwapMomentEstimates.partition_eq_reduce_top_and_norm_le (z : ν) (hz : K.IsAdmissibleModulus4 (AlgNumbers z)) (hNondeg22 : Uniform2 (X z)) {B : SignedDigitExpansion} (hB : B.Is (X z)) :
    partitionValue (w.A.res p.1.P) (X z) = w.restrictValue p (B.top w.W) ∧ norm2 (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have htop : partitionValue w.W (X z) = B.top w.W := by
    simp only [partitionValue, SignedDigitExpansion.top]
    rw [show Setoid.ker (X z) = B.coord3 from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (reduce_partitionElement w.toLocalExpansionData p (SignedDigitExpansion.Is.compare_of_coordinate_dependence hB)).symm
  · rw [← htop, normFromZero_partitionElement_sq (W := w.W) hNondeg22.1, hNondeg22.H]
    have hcard : (Fintype.card (ResidueVector w.D (AlgNumbers z)) : ℝ) = (AlgNumbers z : ℝ) ^ Fintype.card w.D := by
      simp [ResidueVector, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have hCardLePow : cardBound ≤ cardBound ^ (30 * 2) := le_self_pow₀ hOneLeT5 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem gram_pulled_signature_x_le : pairing2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) (construction3.D.residuePartitionElement construction3.D.frame4.X) ≤ construction3.D.baseMoment + cardBound ^ (-145 : ℤ) := by
  classical
  have hX : construction3.D.frame4.X = X x := construction3.hD.2.2.1
  have hU : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 I.exists_uniform_multiplier_of_lifts).1
  have hOneLeT5 : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  obtain ⟨boxX, hBX, hBoxXProp⟩ := SwapMomentEstimates.exists_digit_expansion_off_block I.exists_uniform_multiplier_of_lifts x
  obtain ⟨kX, iX⟩ := SwapMomentEstimates.cancels_and_gram_eq_part w Λ hU x hBX hBoxXProp
  have hStepX := SwapMomentEstimates.reduce_cancels_on_steps_and_gram_neg w p hBX kX
  have hTopNegCompatible : Filtration2.IsOpposite (w.restrictValue p (boxX.top w.W)) (w.restrictValue p (boxX.neg2 w.W)) := by
    have hr := reduce_smul_top_neg_opposite w.toLocalExpansionData p boxX 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨approx4, hNormLeNu⟩ := SwapMomentEstimates.partition_eq_reduce_top_and_norm_le (K := K) x I.hApproxX2 (hU x) hBX
  have hReduceEq2 : construction3.D.residuePartitionElement construction3.D.frame4.X = w.restrictValue p (boxX.top w.W) := by
    show partitionValue (w.A.res p.1.P) construction3.D.frame4.X = _
    rw [hX]
    exact approx4
  have hm : construction3.D.baseMoment = Setup2.galoisMomentSum sc a x := by
    simp only [CapData.baseMoment]
    exact TwoCoordinateReindexing.totalWeight_none_eq_moment_x construction3.hD
  have hLeNegPow : tolerance2 ≤ cardBound ^ (-145 : ℤ) := I.hErrorBound14.trans (SwapMomentEstimates.inv_fifth_pow_le_neg_pow K.T_eq hOneLeT5)
  have growthLabelVertex : pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (boxX.top w.W)) + pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (boxX.neg2 w.W))
      = 0 := Filtration2.IsOpposite.admissible_of_choice hTopNegCompatible hStepX.1
  have hneg := Λ.neg_le x (X x) (hU x) boxX hNormLeNu
  have e1 : pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (boxX.neg2 w.W)) = pairing2 (Λ.part x (X x)) (boxX.neg2 w.W) := by
    rw [hStepX.2, inner_comm, iX, inner_comm]
  rw [hReduceEq2, construction3.first_model_base_eq_pointToModel, hm]
  linarith

theorem gram_reduced_u_y_le : pairing2 (w.restrictValue p construction3.u') (construction3.D.residuePartitionElement construction3.D.Y) ≤ construction3.E.baseMoment + cardBound ^ (-145 : ℤ) := by
  classical
  have hY : construction3.D.Y = X y := construction3.hD.2.2.2.2.2.1
  have hU : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 I.exists_uniform_multiplier_of_lifts).1
  have hOneLeT5 : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  obtain ⟨boxY, hBoxY, hBoxYProp⟩ := SwapMomentEstimates.exists_digit_expansion_off_block I.exists_uniform_multiplier_of_lifts y
  obtain ⟨kY, iY⟩ := SwapMomentEstimates.cancels_and_gram_eq_part w construction3.updatedFamily hU y hBoxY hBoxYProp
  have hStepY := SwapMomentEstimates.reduce_cancels_on_steps_and_gram_neg w p hBoxY kY
  have hTopNegCompatible : Filtration2.IsOpposite (w.restrictValue p (boxY.top w.W)) (w.restrictValue p (boxY.neg2 w.W)) := by
    have hr := reduce_smul_top_neg_opposite w.toLocalExpansionData p boxY 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨approx4, hNormLeNu⟩ := SwapMomentEstimates.partition_eq_reduce_top_and_norm_le (K := K) y I.hYAdmissible2 (hU y) hBoxY
  have hReduceEq2 : construction3.D.residuePartitionElement construction3.D.Y = w.restrictValue p (boxY.top w.W) := by
    show partitionValue (w.A.res p.1.P) construction3.D.Y = _
    rw [hY]
    exact approx4
  have hinj := SwapMomentEstimates.injective_update_of_not_mem_range3 I.hPosInjective α₀ I.hYNotInRange
  have hExtendApply := hinj.extend_apply (slotProfiles K) 0 α₀
  rw [Function.update_self] at hExtendApply
  have hUpdateEq : Setup2.galoisMomentSum sc (Setup2.extendProfile (Function.update pos α₀ y) σ (slotProfiles K)) y =
      totalWeight5 sc.n (slotProfiles K α₀) := by
    rw [SwapMomentEstimates.galois_moment_sum_extend_profile, hExtendApply]
  have hE : construction3.E.baseMoment = totalWeight5 sc.n (slotProfiles K α₀) := by
    simp only [CapData.baseMoment]
    rw [TwoCoordinateReindexing.totalWeight_none_eq_moment_x construction3.hE, SwapMomentEstimates.galois_moment_sum_extend_profile, ← I.hPosEqX, I.hPosInjective.extend_apply]
  have hInvTPowLe : (sc.T ^ 5)⁻¹ ≤ cardBound ^ (-145 : ℤ) := SwapMomentEstimates.inv_fifth_pow_le_neg_pow K.T_eq hOneLeT5
  have hu' : construction3.u' = construction3.updatedFamily.point2 X := rfl
  have growthLabelVertex : pairing2 (w.restrictValue p (construction3.updatedFamily.point2 X)) (w.restrictValue p (boxY.top w.W)) +
      pairing2 (w.restrictValue p (construction3.updatedFamily.point2 X)) (w.restrictValue p (boxY.neg2 w.W)) = 0 := Filtration2.IsOpposite.admissible_of_choice hTopNegCompatible hStepY.1
  have hneg := construction3.updatedFamily.neg_le y (X y) (hU y) boxY hNormLeNu
  rw [hUpdateEq] at hneg
  have e1 : pairing2 (w.restrictValue p (construction3.updatedFamily.point2 X)) (w.restrictValue p (boxY.neg2 w.W)) = pairing2 (construction3.updatedFamily.part y (X y)) (boxY.neg2 w.W) := by
    rw [hStepY.2, inner_comm, iY, inner_comm]
  rw [hReduceEq2, hu', hE]
  linarith

end SwapMoments

end ZeroEstimates.Field.Quantitative2.LowerBound
