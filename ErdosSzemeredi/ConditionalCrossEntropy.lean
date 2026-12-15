import P.Consequences.E.EntropySumProductStateDefinitions

/-!
# Conditional entropy and prediction loss

On each observation fibre, the predictor may assign less than total mass one.
Its expected log loss still bounds the conditional entropy. The proof uses
`log t ≤ t - 1` on positive-weight atoms. The linear error left by this
inequality is controlled by regrouping the sum into observation fibres.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M96991` 13–99.
The finite distribution and conditional entropy are the original `P.M77800`
definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω α β : Type}

-- Project 03 · P.M96991 · lines 13–19 · adapted fibre reindexing
private theorem sumAtomWeightsByFibres (s : Finset Ω) (w : Ω → ℝ)
    (X : Ω → α) (value : α → ℝ) :
    (∑ a ∈ s.image X, value a * ∑ ω ∈ s.filter (fun ω => X ω = a), w ω) =
      ∑ ω ∈ s, w ω * value (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

-- Project 03 · P.M96991 · lines 21–34 · adapted entropy expansions
private theorem partitionEntropyAsAtomLogLoss (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X =
      ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.hProb2 (fun z => X z = X ω)) := by
  rw [FiniteDistribution.partitionEntropy, ← sumAtomWeightsByFibres μ.supp μ.w X
    (fun a => -Real.log (μ.hProb2 (fun z => X z = a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, FiniteDistribution.hProb2]
  ring

private noncomputable def observationMass (μ : FiniteDistribution Ω) (Y : Ω → β) (ω : Ω) : ℝ :=
  μ.hProb2 (fun z => Y z = Y ω)

private noncomputable def jointObservationMass (μ : FiniteDistribution Ω)
    (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  μ.hProb2 (fun z => X z = X ω ∧ Y z = Y ω)

private theorem conditionalEntropyAsAtomLogRatio (μ : FiniteDistribution Ω) (X : Ω → α)
    (Y : Ω → β) :
    μ.condEntropy X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (observationMass μ Y ω) - Real.log (jointObservationMass μ X Y ω)) := by
  rw [FiniteDistribution.condEntropy, partitionEntropyAsAtomLogLoss, partitionEntropyAsAtomLogLoss,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [observationMass, jointObservationMass, Prod.mk.injEq]
  ring

private noncomputable def correctionWeight (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (Q : α → Ω → ℝ) (ω : Ω) : ℝ :=
  μ.w ω * (Q (X ω) ω * observationMass μ Y ω / jointObservationMass μ X Y ω)

-- Project 03 · P.M96991 · lines 45–58 · adapted logarithmic inequality
private theorem logFibreRatioLeScoreLoss {score joint fibre : ℝ}
    (hScore : 0 < score) (hJoint : 0 < joint) (hFibre : 0 < fibre) :
    Real.log fibre - Real.log joint ≤ -Real.log score + (score * fibre / joint - 1) := by
  have hScoreFibre : 0 < score * fibre := mul_pos hScore hFibre
  have hTangent := Real.log_le_sub_one_of_pos (div_pos hScoreFibre hJoint)
  rw [Real.log_div hScoreFibre.ne' hJoint.ne', Real.log_mul hScore.ne' hFibre.ne'] at hTangent
  linarith

-- Project 03 · P.M96991 · lines 84–89 · adapted cancellation within an X-fibre
private theorem normalizedScoreSumLeOne (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α)
    (score : α → ℝ) (hScoreNonnegative : ∀ a, 0 ≤ score a)
    (hScoreMass : ∑ a ∈ s.image X, score a ≤ 1) :
    (∑ ω ∈ s, w ω * (score (X ω) / ∑ z ∈ s.filter (fun z => X z = X ω), w z)) ≤ 1 := by
  let cellMass (a : α) := ∑ ω ∈ s.filter (fun ω => X ω = a), w ω
  change (∑ ω ∈ s, w ω * (score (X ω) / cellMass (X ω))) ≤ 1
  calc
    _ = ∑ a ∈ s.image X, (score a / cellMass a) * cellMass a :=
      (sumAtomWeightsByFibres s w X (fun a => score a / cellMass a)).symm
    _ ≤ ∑ a ∈ s.image X, score a := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hZero : cellMass a = 0
      · rw [hZero, mul_zero]
        exact hScoreNonnegative a
      · exact le_of_eq (div_mul_cancel₀ _ hZero)
    _ ≤ 1 := hScoreMass

-- Project 03 · P.M96991 · lines 59–92 · adapted bound on one observation fibre
private theorem correctionAtMostFibreMass (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (Q : α → Ω → ℝ) (hWeightNonnegative : ∀ ω, 0 ≤ μ.w ω)
    (hSamePrediction : ∀ ω ∈ μ.supp, ∀ z ∈ μ.supp, Y ω = Y z → ∀ a, Q a ω = Q a z)
    {base : Ω} (hBase : base ∈ μ.supp) (hScoreNonnegative : ∀ a, 0 ≤ Q a base)
    (hScoreMass : ∑ a ∈ (μ.supp.filter (fun z => Y z = Y base)).image X, Q a base ≤ 1) :
    (∑ ω ∈ μ.supp.filter (fun z => Y z = Y base), correctionWeight μ X Y Q ω) ≤
      ∑ ω ∈ μ.supp.filter (fun z => Y z = Y base), μ.w ω := by
  let fibre := μ.supp.filter (fun z => Y z = Y base)
  let cellMass (a : α) := ∑ ω ∈ fibre.filter (fun ω => X ω = a), μ.w ω
  have hFactor : ∀ ω ∈ fibre, correctionWeight μ X Y Q ω =
      (∑ z ∈ fibre, μ.w z) * (μ.w ω * (Q (X ω) base / cellMass (X ω))) := by
    intro ω hω
    obtain ⟨hSupport, hObservation⟩ := Finset.mem_filter.mp hω
    have hFibreMass : observationMass μ Y ω = ∑ z ∈ fibre, μ.w z := by
      simp only [observationMass, FiniteDistribution.hProb2, fibre, hObservation]
    have hCellMass : jointObservationMass μ X Y ω = cellMass (X ω) := by
      simp only [jointObservationMass, FiniteDistribution.hProb2, cellMass,
        fibre, Finset.filter_filter, hObservation]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      tauto
    unfold correctionWeight
    rw [hFibreMass, hCellMass, hSamePrediction ω hSupport base hBase hObservation (X ω)]
    ring
  change (∑ ω ∈ fibre, correctionWeight μ X Y Q ω) ≤ ∑ ω ∈ fibre, μ.w ω
  rw [Finset.sum_congr rfl hFactor, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun ω _ => hWeightNonnegative ω)
    (normalizedScoreSumLeOne fibre μ.w X (fun a => Q a base) hScoreNonnegative hScoreMass)

-- Project 03 · P.M96991 · lines 36–99 · w980674 · adapted
/-- Conditional entropy does not exceed the expected log loss of a predictor
with total mass at most one on each observation fibre. -/
theorem conditionalEntropyLeExpectedLogLoss (μ : FiniteDistribution Ω)
    (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.IsProbability)
    (hSamePrediction : ∀ ω ∈ μ.supp, ∀ z ∈ μ.supp, Y ω = Y z → ∀ a, Q a ω = Q a z)
    (hScoreNonnegative : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hScoreMass : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter (fun z => Y z = Y ω)).image X, Q a ω ≤ 1)
    (hScorePositive : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.condEntropy X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hPointwise : ∀ ω ∈ μ.supp,
      μ.w ω * (Real.log (observationMass μ Y ω) - Real.log (jointObservationMass μ X Y ω)) ≤
        μ.w ω * -Real.log (Q (X ω) ω) + (correctionWeight μ X Y Q ω - μ.w ω) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with hZero | hPositive
    · simp [← hZero, correctionWeight]
    have hJointPositive : 0 < jointObservationMass μ X Y ω := by
      unfold jointObservationMass FiniteDistribution.hProb2
      exact lt_of_lt_of_le hPositive
        (Finset.single_le_sum (f := μ.w) (fun i _ => hμ.1 i) (by simp [hω]))
    have hJointLeFibre : jointObservationMass μ X Y ω ≤ observationMass μ Y ω := by
      unfold jointObservationMass observationMass FiniteDistribution.hProb2
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hμ.1 i)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.2⟩
    have hLog := logFibreRatioLeScoreLoss (hScorePositive ω hω hPositive) hJointPositive
      (hJointPositive.trans_le hJointLeFibre)
    calc
      _ ≤ μ.w ω * (-Real.log (Q (X ω) ω) +
          (Q (X ω) ω * observationMass μ Y ω / jointObservationMass μ X Y ω - 1)) :=
        mul_le_mul_of_nonneg_left hLog (hμ.1 ω)
      _ = _ := by unfold correctionWeight; ring

  -- On each Y-fibre the correction costs at most the mass of that fibre.
  have hCorrection : (∑ ω ∈ μ.supp, correctionWeight μ X Y Q ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc
      _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp.filter (fun ω => Y ω = b), μ.w ω := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨base, hBase, rfl⟩ := Finset.mem_image.mp hb
        exact correctionAtMostFibreMass μ X Y Q hμ.1 hSamePrediction hBase
          (hScoreNonnegative base hBase) (hScoreMass base hBase)
      _ = 1 := by
        rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
        exact hμ.2

  rw [conditionalEntropyAsAtomLogRatio]
  calc
    _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (correctionWeight μ X Y Q ω - μ.w ω)) := Finset.sum_le_sum hPointwise
    _ = (∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω)) +
        ((∑ ω ∈ μ.supp, correctionWeight μ X Y Q ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

end ErdosSzemerediTeaching
