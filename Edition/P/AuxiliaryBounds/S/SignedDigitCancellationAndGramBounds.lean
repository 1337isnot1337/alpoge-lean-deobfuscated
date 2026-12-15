/- Reading edition
Uses signed digit expansions to isolate individual graded contributions to Gram pairings
and transfers cancellation and pairing identities through reduction.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.ShiftedModelReductionInvariants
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

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.DigitCancellation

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

end ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.DigitCancellation

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShiftedModelComparison

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem exists_digit_expansions_with_cancellation : ∃ B expansion4 expansionY : SignedDigitExpansion, (B.Is fun o => (construction3.D.frame4.X o, construction3.D.frame4.T₀ o, construction3.D.Y o)) ∧ expansion4.Is construction3.D.frame4.X ∧
    expansionY.Is construction3.D.Y ∧
    -cardBound ^ (-145 : ℤ) ≤ pairing2 (w.restrictValue p construction3.u') (w.restrictValue p (expansion4.neg2 w.W)) ∧
    -(construction3.D.hDigitSumMem + cardBound ^ (-145 : ℤ)) ≤ pairing2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) (w.restrictValue p (expansionY.neg2 w.W)) ∧
    Filtration2.IsOpposite (w.restrictValue p (B.top w.W)) (w.restrictValue p (B.neg2 w.W)) ∧
    Filtration2.IsOpposite (w.restrictValue p (expansion4.top w.W)) (w.restrictValue p (expansion4.neg2 w.W)) ∧
    Filtration2.IsOpposite (w.restrictValue p (expansionY.top w.W)) (w.restrictValue p (expansionY.neg2 w.W)) ∧
    Filtration2.CancelsOnSteps (w.restrictValue p (expansionY.top w.W)) (w.restrictValue p (expansionY.neg2 w.W)) (w.restrictValue p construction3.u') ∧
    Filtration2.CancelsOnSteps (w.restrictValue p (expansion4.top w.W)) (w.restrictValue p (expansion4.neg2 w.W)) (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := construction3.hD
  have hY : construction3.D.Y = X y := hUy
  have hU : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 I.exists_uniform_multiplier_of_lifts).1
  have hOneLeCard : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have hCardNonneg : (0 : ℝ) ≤ cardBound := by linarith
  obtain ⟨B, hB⟩ := Uniform2.exists_signed_digit_expansion2 I.exists_uniform_multiplier_of_lifts
  obtain ⟨expansion4, hBX, hXSpec⟩ := DigitCancellation.exists_digit_expansion_off_block I.exists_uniform_multiplier_of_lifts x
  obtain ⟨expansionY, hBDef, hYSpec⟩ := DigitCancellation.exists_digit_expansion_off_block I.exists_uniform_multiplier_of_lifts y
  have hBt : B.Is fun o => (construction3.D.frame4.X o, construction3.D.frame4.T₀ o, construction3.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.coord3
    rw [← show Setoid.ker (fun o γ => X γ o) = B.coord3 from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : OtherIndices2 x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases hEq25 : γ = y
        · subst hEq25; exact h3
        · exact h2 ⟨γ, hγx, hEq25⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.hPosInjective (hα.trans I.hPosEqX.symm))
  have hu' : construction3.u' = construction3.updatedFamily.point2 X := rfl
  obtain ⟨hCancelXU, hXUpdatedSpec⟩ := DigitCancellation.cancels_and_gram_eq_part w construction3.updatedFamily hU x hBX hXSpec
  obtain ⟨hCancelYU, -⟩ := DigitCancellation.cancels_and_gram_eq_part w construction3.updatedFamily hU y hBDef hYSpec
  obtain ⟨hCancelX, -⟩ := DigitCancellation.cancels_and_gram_eq_part w Λ hU x hBX hXSpec
  obtain ⟨hCancelY, hYLambdaSpec⟩ := DigitCancellation.cancels_and_gram_eq_part w Λ hU y hBDef hYSpec
  have hBasisXU := DigitCancellation.reduce_cancels_on_steps_and_gram_neg w p hBX hCancelXU
  have hBasisYU := DigitCancellation.reduce_cancels_on_steps_and_gram_neg w p hBDef hCancelYU
  have hBasisX := DigitCancellation.reduce_cancels_on_steps_and_gram_neg w p hBX hCancelX
  have hBasisY := DigitCancellation.reduce_cancels_on_steps_and_gram_neg w p hBDef hCancelY
  have hTopNegCompatible : ∀ B' : SignedDigitExpansion, Filtration2.IsOpposite (w.restrictValue p (B'.top w.W)) (w.restrictValue p (B'.neg2 w.W)) := fun B' => by
    have hr := reduce_smul_top_neg_opposite w.toLocalExpansionData p B' 1
    simp only [one_smul] at hr
    exact hr
  have hBoundLeCardPow : tolerance2 ≤ cardBound ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = cardBound ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : cardBound ^ (-150 : ℤ) ≤ cardBound ^ (-145 : ℤ) := zpow_le_zpow_right₀ hOneLeCard (by norm_num)
    linarith [I.hErrorBound14]
  have hTopNormSq : norm2 (expansionY.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : partitionValue w.W (X y) = expansionY.top w.W := by
      simp only [partitionValue, SignedDigitExpansion.top]
      rw [show Setoid.ker (X y) = expansionY.coord3 from hBDef]
    rw [← htop, normFromZero_partitionElement_sq (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (ResidueVector w.D (AlgNumbers y)) : ℝ) = (AlgNumbers y : ℝ) ^ Fintype.card w.D := by
      simp [ResidueVector, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.hYAdmissible2.2.2.2
    have hCardLePow : cardBound ≤ cardBound ^ (30 * 2) := le_self_pow₀ hOneLeCard (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have hDegEq : construction3.D.hDigitSumMem = Setup2.galoisMomentSum sc a y := by
    simp only [CapData.hDigitSumMem, Setup2.galoisMomentSum, ha]
    rfl
  have hx0 : construction3.updatedFamily.part x (X x) = 0 := by rw [construction3.hUpdatedPartZeroOffRange x hxr]; rfl
  refine ⟨B, expansion4, expansionY, hBt, hX ▸ hBX, hY ▸ hBDef, ?_, ?_, hTopNegCompatible B, hTopNegCompatible expansion4, hTopNegCompatible expansionY, ?_, ?_⟩
  · rw [hu', hBasisXU.2, inner_comm, hXUpdatedSpec, hx0, inner_zero_right2]
    exact neg_nonpos.2 (zpow_nonneg hCardNonneg _)
  · rw [construction3.first_model_base_eq_pointToModel, hBasisY.2, inner_comm, hYLambdaSpec, inner_comm, hDegEq]
    have := Λ.neg_le y (X y) (hU y) expansionY hTopNormSq
    linarith
  · rw [hu']; exact hBasisYU.1
  · rw [construction3.first_model_base_eq_pointToModel]; exact hBasisX.1

end ShiftedModelComparison

end ZeroEstimates.Field.Quantitative2.LowerBound
