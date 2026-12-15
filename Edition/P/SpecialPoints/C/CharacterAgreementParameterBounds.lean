/- Reading edition
Establishes quantitative bounds for auxiliary integer parameters and uses them to derive
uniform statements about character agreement and associated representations.
-/

import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.A.AckermannTowerComparisons
import P.SpecialPoints.P.PeriodAndThetaTransferConditions

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.IsRelated2
open Siegel2.N
variable [Sc]
theorem even_odd_decomp_bound (g : ℕ) : FieldInequalityAt (Condition g) (Condition (reduce2 g)) 9999 := by unfold reduce2; infer_instance
theorem uniform_flag_bound_of_step (g : ℕ) : FieldInequalityAt (Condition g) (Condition (GrowthBounds.level2 g)) (affineLineGrading 1) := by
  have b : FieldInequalityAt (Condition g) (Condition (g + 99)) 99 := inferInstance
  have : FieldInequalityAt (Condition g) (Condition (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (iterate_add_apply2 1 99 R).symm)⟩
  unfold GrowthBounds.level2
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem two_parameter_height_bound (g n : ℕ) : FieldInequalityAt ((Condition g).conj2 (Condition n)) (Condition (admissibleThetaLevel g n)) (affineLineGrading 1) := by
  have r := even_odd_decomp_bound g
  unfold admissibleThetaLevel galoisThetaLevel levelConstant2 generatedScoreLowerBound thetaGenerationLevel gaussianMomentCost gaussianSumCost
  generalize reduce2 g = x at r
  infer_instance
theorem reduce2 (h : SiegelReductionBound2) : AdaptedPolynomialBasis := fun g => .up (.intro (1 / Siegel2.N.reduce2 g : ℝ) (b := ⟨fun R s => show |(1 / (Siegel2.N.reduce2 g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((even_odd_decomp_bound g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (siegelConstant_pos g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem base_proof (h : ThetaBaseLevelProperty) : ThetaBaseExistence := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (admissibleThetaLevel g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (two_parameter_height_bound g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨admissibleThetaLevel_pos _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : Ackermann2.uniformSiegelLevelEstimates)
include h
theorem normalized_theta_galois_existence : NormalizedThetaGaloisExistence := fun g => .intro _ (b := uniform_flag_bound_of_step g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.is_galois_of_algebraic_alg_closed⟩
theorem grading_rep : FrobeniusGradingExists := fun g => .intro _ (b := uniform_flag_bound_of_step g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.grading_rep⟩⟩
theorem ht : uniformHeightOrSubspace := fun g => .intro _ (b := uniform_flag_bound_of_step g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (GrowthBounds.E 90 M)
  (b := ⟨fun _ s => (PureShimuraBounds2.H.towerE_le_A 90 M).trans ((aLeM 90 M).trans (monotone_A le_rfl s.2))⟩) (h g M m d).2)⟩
end PureShimuraBounds2.WeightedTensor.IsRelated2
