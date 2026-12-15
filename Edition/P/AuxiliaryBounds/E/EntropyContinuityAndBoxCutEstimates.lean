/- Reading edition
Bounds the distance between values at two nondegenerate maps by a binary entropy term when
they rarely disagree. Derives eventual estimates for box cuts at six against scaled lifts.
-/

module

public import P.AuxiliaryBounds.T.TowerShiftBoundStructures
public import P.AuxiliaryBounds.E.EquivariantPartitionBoxConstruction
import P.AuxiliaryBounds.A.ApproxShiftInvarianceDistanceBounds

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (invLogPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (eventually_log_power_absorption eventually_invPowers_pos_antitone eventually_one_le_invLogPow_mul_lambda eventually_scale_pos)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone EquivariantPartitions

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [W.IsDense]
theorem dist_le_of_disagreement_bound [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  dist_le_entropy_of_approx_le hx h hE hRenamed hτ h2

private theorem eventually_sqrt_le_inv_log_pow_mul_lam3 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ x : ℝ,
    x ≤ c * s.t * s.invLogPow (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.invLogPow b * s.lam := by
  filter_upwards [eventually_log_power_absorption c 1 (2 * b), eventually_scale_pos] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.invLogPow b ^ 2 = s.invLogPow (2 * b) := by rw [Sc.invLogPow, Sc.invLogPow, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.invLogPow; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem eventually_exists_box_orbit_extension (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ B : Box (s.basePowAddTwo n C₀ (ex n j + 1)) (s.basePowAddTwo n C₀ (ex n j)), ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) ≤ 1) ∧
      (norm2 (fixedProj (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        IsShiftCompatible T j (s.invLogPow a' * s.lam) (orbitExtension B.shiftedCoordinate (stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [eventually_withinBounds2 n C₀, eventually_liftApproxParams_budget n h₀, eventually_seven_le_prime h₀, eventually_scale_pos, eventually_sqrt_le_inv_log_pow_mul_lam3 6656 a', eventually_one_le_invLogPow_mul_lambda a',
    eventually_one_le_invLogPow_mul_lambda (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have hLamPos12 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have hLamRatio : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, sh⟩ :=
    exists_fixed_point_near_lifts (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [hLamRatio] at controlled_approx_of_same_point sh
  refine ⟨z, hFixedPair, fun E hE => (controlled_approx_of_same_point E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.invLogPow (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg hLamPos12.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem eventually_dist_stabilizer_proj_q_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (B : Box (s.basePowAddTwo n C₀ (ex n (j + 1) + 1)) (s.basePowAddTwo n C₀ 1)) (δ : ℝ) (yh), ApproximateGrowthBounds T j δ yh →
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
        dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invLogPow a * s.lam → norm2 (fixedProj (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        norm2 (fixedProj (stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z))) ≤ s.invLogPow a * s.lam →
        ∀ E, PrimePowerApproximation s E (lift2 B.shiftedCoordinate) →
          dist (stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)) (T.q j E) ≤ s.invLogPow a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [eventually_withinBounds2 n C₀, eventually_liftApproxParams_budget n h₀, eventually_seven_le_prime h₀, eventually_scale_pos, eventually_invPowers_pos_antitone, eventually_log_power_absorption 32 0 a',
    eventually_one_le_invLogPow_mul_lambda (a' + 1), eventually_one_le_invLogPow_mul_lambda (2 * b + 1 + 1), eventually_sqrt_le_inv_log_pow_mul_lam3 320 b,
    eventually_sqrt_le_inv_log_pow_mul_lam3 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have hLamPos12 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, last⟩ :=
    exists_fixed_box_approx_and_cut_proj_bound (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at controlled_approx_of_same_point last h32
  refine ⟨z, hFixedPair, fun E₁ E₂ h₁ h₂ => (controlled_approx_of_same_point E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) hLamPos12.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) hLamPos12.le
  have hMulLe := mul_le_mul_of_nonneg_right h32 hLamPos12.le
  have hProdNonneg := mul_nonneg (pos b).le hLamPos12.le
  have hInvLogLe : s.invLogPow b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.invLogPow]; linarith)) hLamPos12.le
  rw [← hb] at hq
  set invLogTerm := s.invLogPow (2 * b + 1 + 1)
  set e := 4 * (invLogTerm * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show invLogTerm * s.lam + 3 * e ≤ 16 * (invLogTerm * s.lam) by linarith)
    (mul_nonneg hLamPos12.le t0)
  have r := hr (20 * s.lam * s.t * (invLogTerm * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.invLogPow b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg hLamPos12.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.invLogPow b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.invLogPow b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg hProdNonneg S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg hProdNonneg (sub_nonneg.2 hInvLogLe)])
  linarith

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
