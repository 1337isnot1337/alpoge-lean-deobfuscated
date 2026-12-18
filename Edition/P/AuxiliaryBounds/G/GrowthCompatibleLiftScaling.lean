/- Reading edition
Shows that a compatible lift survives scaling by ρ ≥ 1 with a capped energy, yields a
window lift within squared distance l²/ρ, and that such lifts produce growth functions one
level higher.
-/

module

public import P.AuxiliaryBounds.P.PencilFibreInterpolationLifts

import P.AuxiliaryBounds.T.TransitionWeightLiftDistances

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}
  [W.IsDense]

theorem GrowthLiftData.lift_meet_smul_energy (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)
    {q : DigitFamily W (j + 1)} (hq : O.Lift (upperThreshold η l) (energy η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • energy η l)
      (meet2 W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.one_le_l]
  have hR : l ≤ (upperThreshold η l : ℝ) := by
    rw [upperThreshold, Real.coe_toNNReal _ (by unfold hi2; nlinarith [h.hEtaPos, h.one_le_l])]; unfold hi2
    nlinarith [h.hEtaPos, h.one_le_l]
  refine EvalBounds.lift_meet h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(upperThreshold η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.energy_le_and_pos_iff μ).1, h.hComponent9, h.hEtaPos]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.energy_le_and_pos_iff μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem GrowthLiftData.exists_window_lift_with_meet_bound (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)
    {q : DigitFamily W (j + 1)} (hq : O.Lift (upperThreshold η l) (energy η l) q) :
    ∃ G', O.Lift 1 (windowWeight η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Uniform2 L →
      dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.one_le_l]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • energy η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • meet2 W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.lift_meet_smul_energy h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowWeight η l μ) ^ 2 ∂logMeasure p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowWeight η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • windowWeight η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (EvalBounds.integral_sq_clipped_window_error_le h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := exists_lift_of_tendsto_integral_sq_sub h hG lim (is_admissible_weight_window_weight η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (EvalBounds.dist_lift_sq_eq_integral_log_measure h hG (O.lift_meet_smul_energy h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (EvalBounds.integral_sq_clipped_window_error_le h hρ)⟩

theorem GrowthLiftData.Lift.is_growth_function {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G)
    {G' : DigitFamily W (j + 1)} (hG' : O.Lift 1 (windowWeight η l) G') : Good D η l (j + 1) G' := by
  refine ⟨hG'.symmetric2, fun β E hE => hG'.scaleParameter h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : degree4 D η l j 1 (windowWeight η l) E = windowSum D η l (j + 1) E := by
      refine finsetBoxSum_congr fun i hi => congrArg (D.digitCone · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [EvalBounds.transition_weights_apply (γ := windowWeight η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.controlled_approx_of_same_point E hE
  · rw [hG'.mass2 h hG hE, h.integral_window_indicator.1]; push_cast; ring
  · exact hG.up_le_prepend_digit_of_intermediate h hG'.symmetric2 (by simpa using hG'.le)
      (by simpa using (lift_smul_up h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (lift_prepend_digit O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
