/- Reading edition
Bounds conditional event entropy by binary logarithmic loss for arbitrary predictions
strictly between zero and one, both fiberwise and as an expectation.
-/

module
public import P.Consequences.B.BinaryEntropyAndProbabilityBounds
public import P.Consequences.U.UpperLevelEntropyWeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.BinaryLogLoss
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem condEntropy_le_sum_binary_log_loss (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.condEntropy B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.hProb2 fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold FiniteDistribution.condEntropy
  rw [BinaryEntropyBounds.entropy_event_pair_eq_sum]
  unfold FiniteDistribution.partitionEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := BinaryEntropyBounds.prob_and_add_prob_not_and μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.hProb2 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact UpperLevelWeights.entropy_gap_le_neg_log_sum ha hb (hq y).1 (hq y).2

theorem sum_event_fibers_eq_sum_filter (μ : FiniteDistribution Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.hProb2 fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold FiniteDistribution.hProb2
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem condEntropy_le_expect_binary_log_loss (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.condEntropy B Y ≤ μ.expect2 fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (condEntropy_le_sum_binary_log_loss μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_event_fibers_eq_sum_filter μ B Y (fun y => -Real.log (q y)),
    sum_event_fibers_eq_sum_filter μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold FiniteDistribution.expect2
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end ArithmeticResults.SumProduct2.BinaryLogLoss
