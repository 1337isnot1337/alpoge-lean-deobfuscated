/- Reading edition
Compute the pairing of mixtures of window lifts. For j ≤ n, bound lifts of the tent weight
by 2l√(n+1). Lift the scaled rows and identify the cut at 6 of the interpolant on {0,2,3}.
-/

module

public import P.PrimeCoordinates.I.IteratedGrowthFunctionLifts
import P.PrimeCoordinates.T.ThresholdBranchWeights

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RowInterpolation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} [W.IsDense]

private theorem window_indicator_mul_self (μ : ℝ) : (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := by
  by_cases hμ : μ ∈ scaleWindow η l <;> simp [windowIndicator, hμ]
private theorem tentWeight_sq_integral_le (D : WeightedSupportSystem W) (h : WindowParams p η l) :
    ∫ μ, (tentWeight η l μ * tentWeight η l μ : ℝ) ∂logMeasure p ≤ (η * l / 2) ^ 2 * windowLogWidth η := by
  have m := D.measure_finite_support_mass
  rw [D.measure_eq_canonical (by have := h.seven_le_p; omega)] at m
  have := m.1
  rw [← h.window_indicator_moments.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((window_indicator_admissible η l).integrable2 m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.tentWeight_bound_and_pos_iff μ
  by_cases hμ : μ ∈ scaleWindow η l
  · simpa [windowIndicator, hμ, sq] using mul_self_le_mul_self (tentWeight η l μ).2 le
  · simp [windowIndicator, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : GrowthActionCompatibility D η l G} (h : WindowParams p η l) (hG : Good D η l j G) {G' q x : LevelFunction W (j + 1)}
include h hG
theorem lift_mix_window (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.lift_smul_up_zero h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem gram_mix_window_lifts (hG' : O.Lift 1 (windowIndicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : Uniform2 E) :
    pairing2 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * windowLogWidth η := by
  have prod : ∀ μ, ((α • windowIndicator η l) μ * (α' • windowIndicator η l) μ : ℝ) = α * α' * windowIndicator η l μ := fun μ => by
    rw [← window_indicator_mul_self μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(lift_mix_window h hG hG' hα).inner_eq_integral_mul h hG (lift_mix_window h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.window_indicator_moments.1]
  push_cast
  ring
theorem norm_lift_le (hq : O.Lift (upperThreshold η l) (tentWeight η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : Uniform2 E) :
    norm2 (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ windowLogWidth η := by linarith [h.windowLogWidth_bounds.1, h.eta_pos]
  have w₁ : windowLogWidth η ≤ 1 := by linarith [h.windowLogWidth_bounds.2.1, h.eta_lt_quarter]
  have R : (upperThreshold η l * upperThreshold η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (upperThreshold η l).2 (by rw [DigitPartitions.coe_upperThreshold h]; nlinarith [h.eta_lt_quarter])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.eta_pos; positivity) (by nlinarith [h.eta_lt_quarter]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← inner_self, hq.inner_eq_integral_mul h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((tentWeight_sq_integral_le D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem exists_indicator_lift_of_scaled_row (hG' : O.Lift 1 (windowIndicator η l) G') (hx : x = prependDigit G ∨ x = G') : ∃ S, MeasurableSet S ∧ scaleWindow η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_successor_one h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨scaleWindow η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ scaleWindow η l <;> simp [windowIndicator, hμ]
theorem three_node_interp_polar_and_cut (hq : O.Lift (upperThreshold η l) (tentWeight η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : scaleWindow η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : Uniform2 (pair2 E₁ E₂)) :
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) (projectivePairSum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) (projectivePairSum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      projectivePairSum q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_tentWeight_lift_of_indicator_lift h hG hS hA hx
  refine ⟨by simpa using (hx.controlledApprox_fibreInterp h hG hE _ (DigitPartitions.card_zeroTwoThree h).ge (DigitPartitions.six_not_mem_zeroTwoThree h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [projectivePairSum, projectivePairSum, hq'.unique2 h hG hq .rfl (nondegenerate_shear hE _).1.uniform_fst]

end AuxiliaryTheory.PrimeCoordinates.RowInterpolation
