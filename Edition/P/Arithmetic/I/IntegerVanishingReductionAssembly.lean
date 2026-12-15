/- Reading edition
Combines tuple selection, height control, rule system estimates and Witt polynomial
arguments to derive the integer vanishing reduction from auxiliary hypotheses.
-/

import P.Arithmetic.S.StageProductMembershipCriteria
import P.Arithmetic.F.FiniteRuleSystemsToIntegerVanishing

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem tuple_valuation_of_height_bounds (hf : ExistsAdmissibleRuleParameters) (hWitness : RoundedTupleValidity) (hs : GridEvaluationLogHeightBound) (hTopLeftEqOne : ConstantTupleScaleBounds) : ValidBalancedTupleExistence := by
  intro ι κ φ _ _ _ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 Q J z ρ u g τ γ hIndexJ hH
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (one_le_imported_constant_size k)) hIndexJ
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ integerLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hJPos
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, hPush⟩ := hf ι φ s k c1 finiteness_branch_of_auxiliary_results (by omega) hPowerLower2 g τ γ (fun j f => integerLogHeight (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, hWitness hs hTopLeftEqOne ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 Q J z ρ u g τ γ x hIndexJ ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((hPush i f).1 hi).2), hA, hG⟩

theorem fixed_parameter_reduction_of_aux (h1 : PointMorphisms) (hOneAux3 : DimensionGainOfNonzeroEvaluation) (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hGaloisInput : SizeAndRuleSystemWellFormed) (hGaloisStep : ExistsAdmissibleRuleParameters) (hGaloisAux : RoundedTupleValidity) (hStep4 : GridEvaluationLogHeightBound) (hGrowth : InertiaFiniteness) (hPowerLowerBound : StageRelativeDimensionGainBound) (hPowerStep : WittVanishingFromStageBounds)
    (hTopLeftEqOne : ConstantTupleScaleBounds) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), FiniteRuleSystemVanishingReduction ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2
  obtain ⟨hk, hwf⟩ := hGaloisInput ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2
  refine ⟨tupleRuleSystems ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ hIndexJ hH
    obtain ⟨x, hV, hF⟩ := tuple_valuation_of_height_bounds hGaloisStep hGaloisAux hStep4 hTopLeftEqOne ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 Q J z ρ u g τ γ hIndexJ hH
    refine ⟨ruleSystem ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, vertexInput (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN hNCubeLe hR
    exact hPowerStep h1 hOneAux3 h1f h2 hGrowth hPowerLowerBound hTopLeftEqOne ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u g τ γ x p N _ _
      (fun i f => integerLogHeight (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN hNCubeLe (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem integer_reduction_of_null_membership (h1 : PointMorphisms) (hOneAux3 : DimensionGainOfNonzeroEvaluation) (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hGaloisInput : SizeAndRuleSystemWellFormed) (hGaloisStep : ExistsAdmissibleRuleParameters) (hGaloisAux : RoundedTupleValidity) (hStep4 : GridEvaluationLogHeightBound) (hGrowth : InertiaFiniteness) (hPowerLowerBound : StageRelativeDimensionGainBound) (hPowerStep : WittVanishingFromStageBounds)
    (hTopLeftEqOne : ConstantTupleScaleBounds) : IntegerVanishingReduction importedConstantSizeC :=
  integer_vanishing_of_finite_systems (fixed_parameter_reduction_of_aux h1 hOneAux3 h1f h2 hGaloisInput hGaloisStep hGaloisAux hStep4 hGrowth hPowerLowerBound hPowerStep hTopLeftEqOne)

theorem integer_reduction_of_aux_estimates (h1 : PointMorphisms) (hOneAux3 : DimensionGainOfNonzeroEvaluation) (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hGaloisInput : SizeAndRuleSystemWellFormed) (hGaloisStep : ExistsAdmissibleRuleParameters) (hGaloisAux : RoundedTupleValidity) (hStep4 : GridEvaluationLogHeightBound)
    (hMainInput : StageMembershipFromComponentBounds) (hGeneralEstimate : CopiedProductWeightBound) (hRhoSpec : RenamedWittWeightBounds) (hYEstimate : RelationMonomialMembership) (hPiEstimate : FrobeniusPowerMembership) (hCopyEstimate : WittExpansionRemainderMembership) (hPowerLowerBound : StageRelativeDimensionGainBound) (hPowerStep : WittVanishingFromStageBounds) (hTopLeftEqOne : ConstantTupleScaleBounds) :
    IntegerVanishingReduction importedConstantSizeC :=
  integer_reduction_of_null_membership h1 hOneAux3 h1f h2 hGaloisInput hGaloisStep hGaloisAux hStep4 (hMainInput h1f hTopLeftEqOne hGeneralEstimate hRhoSpec hYEstimate hPiEstimate hCopyEstimate) hPowerLowerBound hPowerStep hTopLeftEqOne

end ArithmeticCore.ConstantTuple2
