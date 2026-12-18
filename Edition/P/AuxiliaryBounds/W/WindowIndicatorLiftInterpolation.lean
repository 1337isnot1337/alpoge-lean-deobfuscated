/- Reading edition
Shows that convex combinations of window-indicator lifts are again lifts. Computes their
Gram pairings, bounds lift norms by 2l√(n+1), and identifies fibre interpolation at six
with a lift that is a fixed polar element.
-/

module

public import P.AuxiliaryBounds.L.LiftStepsAndOrderedLevelTower

import P.AuxiliaryBounds.B.BranchWeightsOnZeroTwoThreePoints

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (cut2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}
  [W.IsDense]

variable {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G) {G' q x : DigitFamily W (j + 1)}

include h hG

theorem lift_smul_window_indicator_mix_rows (hG' : O.Lift 1 (windowWeight η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowWeight η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (GrowthLiftData.lift_smul_up (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem gram_mixed_rows (hG' : O.Lift 1 (windowWeight η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : Uniform2 E) : pairing2 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * logWindowWidth η := by
  have i : ∫ μ, ((α • windowWeight η l) μ * (α' • windowWeight η l) μ : ℝ) ∂logMeasure p =
      α * α' * logWindowWidth η := by
    rw [← h.integral_window_indicator.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]
  rw [(lift_smul_window_indicator_mix_rows h hG hG' hα).inner_eq_integral_mul h hG (lift_smul_window_indicator_mix_rows h hG hG' hα') hE, i]
  push_cast; ring

theorem norm_energy_lift_le (hq : O.Lift (upperThreshold η l) (energy η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : Uniform2 E) :
    norm2 (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (energy η l μ * energy η l μ : ℝ) ∂logMeasure p ≤
      ∫ μ, (l / 8) ^ 2 * (windowWeight η l μ : ℝ) ∂logMeasure p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.integral_window_indicator.1]; linarith [h.hEtaPos, h.dyadic_scale_le_eta.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.energy_le_and_pos_iff μ
    rcases eq_zero_or_pos (energy η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (energy η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.hComponent9, h.one_le_l])
      simpa [windowWeight, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.integral_window_indicator.1] at ψ
  have wpos : 0 ≤ logWindowWidth η := by linarith [h.hEtaPos, h.dyadic_scale_le_eta.1]
  have sq : norm2 (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.hComponent9, h.one_le_l]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.hEtaPos, h.one_le_l]) a).trans_eq (by ring)
    have B : (j : ℝ) * logWindowWidth η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.dyadic_scale_le_eta.2.1, h.hComponent9]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← inner_self,
      hq.inner_eq_integral_mul h hG hq hE, DigitPartitions.upperThreshold_eq h]
    nlinarith [h.one_le_l, ψ, h.dyadic_scale_le_eta.2.1, h.hComponent9]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.one_le_l; positivity) sq

theorem exists_measurable_superset_indicator_lift (hG' : O.Lift 1 (windowWeight η l) G') (hx : x = prependDigit G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ joinShiftedUnit η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_prepend_digit h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [windowWeight, joinShiftedUnit, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem fibre_interp_six_eq_energy_shifted_step (hq : O.Lift (upperThreshold η l) (energy η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : joinShiftedUnit η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : Uniform2 (pair2 E₁ E₂)) :
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    cut2 W (doubleLowerThreshold η l)
            (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_energy_lift_of_indicator_lift h hG hS hA hx
  refine ⟨by simpa using (hx.fibre_interp_shifted_step_approx_and_polar2 h hG hE (zeroTwoThreePoints p) (DigitPartitions.card_zeroTwoThree h).ge
    (DigitPartitions.six_not_mem_zeroTwoThreePoints h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, component2, component2, hq'.unique2 h hG hq (ae_eq_refl _) (nondegenerate_shear hE _).1.of_pair_left]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
