/- Reading edition
Shows that on suitable reduced regions of Siegel space some theta constant has norm at
least one half, then deduces a uniform positive lower bound for all sufficiently large
levels.
-/

module
public import P.AbelianHeights.W.WeightedThetaCosetTailEstimates
public import P.AbelianHeights.T.ThetaCharacteristicAveraging
public import P.Arithmetic.H.HolomorphicFunctionAlgebraAndJacobian
import P.AbelianHeights.W.WeightedThetaSeriesDerivatives
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds
import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

theorem exists_theta_norm_ge_half2 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : UniformThetaEstimates g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∃ a : ThetaCharacteristic g M, 1 / 2 ≤ ‖thetaConstant M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / thetaErrorDenominator g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_theta_error_denominator g)
  have hC : WeightedThetaTailBound g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have hThetaZero : thetaExpTerm τ 0 (0 : Fin g → ℝ) = 1 := by simp [thetaExpTerm]
  have hw0 : multisetMonomial 0 (0 : Fin g → ℝ) = 1 := by simp [multisetMonomial]
  rw [hu, hThetaZero, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have hHalfLeNorm : 1 / 2 ≤ ‖weightedCosetThetaSum 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (weightedCosetThetaSum 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, hTailBound⟩ := exists_bounded_theta_combination hM (0 : Fin g → ℤ)
  have hsum := hTailBound 0 τ hτ.1 0
  rw [hu] at hsum
  have hThetaEq : ∀ c, weightedThetaSeries2 0 M τ 0 c = thetaConstant M τ c := fun c => by
    rw [thetaConstant]
    exact (theta_eq_weightedTheta_zero M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖thetaConstant M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖weightedCosetThetaSum 0 M τ 0 0‖ := hHalfLeNorm
    _ = ‖∑ c, l c * thetaConstant M τ c‖ := by simp only [hsum, hThetaEq]
    _ ≤ ∑ c, ‖l c‖ * ‖thetaConstant M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖thetaConstant M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖thetaConstant M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖thetaConstant M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖thetaConstant M τ c₀‖ := one_mul _

theorem eventual_theta_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
      ∃ a : ThetaCharacteristic g M, c₀ ≤ ‖thetaConstant M τ a‖ := by
  obtain ⟨M₀, hM0Spec⟩ := eventually_theta_estimates g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM hBigM =>
    exists_theta_norm_ge_half2 hBigM (hM0Spec M hM)⟩

end ArithmeticCore.AbelianHeights2
