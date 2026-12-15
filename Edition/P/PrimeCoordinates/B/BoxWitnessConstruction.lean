/- Reading edition
Bounds distances between values at nearly equal partitions by binary entropy, then
constructs fixed box witnesses close to scaled partition plus tower vectors with
controlled projected norms.
-/

module

public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.PrimeCoordinates.P.ProjectedTowerApproximationBounds
import P.PrimeCoordinates.S.StabilizerProjectionAtSix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone EquivariantPartitions

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [W.IsDense]
theorem dist_le_of_close_partitions [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  dist_le_entropy_of_approx_le hx h hE hRenamed hτ h2

private theorem sqrt_le_errorBound (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ x : ℝ,
    x ≤ c * s.t * s.invLogPow (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.invLogPow b * s.lam := by
  filter_upwards [eventually_log_power_absorption c 1 (2 * b), eventually_invPowers_pos_antitone, eventually_le_lambda 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.invLogPow b ^ 2 = s.invLogPow (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem exists_box_witness (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ B : Box (s.budget n C₀ (ex n j + 1)) (s.budget n C₀ (ex n j)), ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) ≤ 1) ∧
      (norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        TaggedSlotIndex T j (s.invLogPow a' * s.lam) (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [eventually_goodPrime_ge_seven2 h₀, eventually_primePower_withinBounds n C₀, eventually_forward_sample_bounds n h₀, eventually_scale_pos, sqrt_le_errorBound 40 (a' + 1), eventually_log_power_absorption 3 0 a',
    eventually_one_le_invLogPow_mul_lambda (a' + 1), eventually_one_le_invLogPow_mul_lambda (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, hLe3, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have endpointCutWeight : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, main⟩ := exists_pair_fixed_tower_approximation (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [endpointCutWeight] at controlled_approx_of_same_point main
  refine ⟨z, hFixedPair, fun E hE => (controlled_approx_of_same_point E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.invLogPow (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem exists_box_witness_step (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (B : Box (s.budget n C₀ (ex n (j + 1) + 1)) (s.budget n C₀ 1)) (δ : ℝ) (yh), TowerSandwichBounds T j δ yh →
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) → dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invLogPow a * s.lam → norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z))) ≤ s.invLogPow a * s.lam →
        ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) → dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) (T.q j E) ≤ s.invLogPow a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [eventually_goodPrime_ge_seven2 h₀, eventually_primePower_withinBounds n C₀, eventually_forward_sample_bounds n h₀, eventually_scale_pos, sqrt_le_errorBound 320 b, sqrt_le_errorBound 572 c, eventually_log_power_absorption 17 0 a',
    eventually_one_le_invLogPow_mul_lambda (2 * b + 1 + 1), eventually_invPowers_pos_antitone, eventually_le_log (2 * √(n + 1))] with
    s hp ok sz ⟨ht, hLe3, _⟩ root hErrorBound13 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have endpointCutWeight : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, main⟩ := exists_fixed_box_with_cut_bound (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, endpointCutWeight] at controlled_approx_of_same_point main
  refine ⟨z, hFixedPair, fun E₁ E₂ h₁ h₂ => (controlled_approx_of_same_point E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.invLogPow (2 * b + 1 + 1) * s.lam with hx
  have hXLeScaledB : x ≤ s.invLogPow b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have hScaledBLeScaledC : s.invLogPow b * s.lam ≤ s.invLogPow c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have hScaledBLeLamMulT : s.invLogPow b * s.lam ≤ s.lam * s.t := by
    have : s.invLogPow b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := hErrorBound13 (22 * (s.invLogPow b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.invLogPow b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.invLogPow b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hLastMulLe := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hLastMulLe
  linarith

end AuxiliaryTheory.PrimeCoordinates
