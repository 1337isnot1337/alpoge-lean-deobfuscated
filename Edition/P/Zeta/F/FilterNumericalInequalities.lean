/- Reading edition
Proves two elementary numerical inequalities bounding a binomial-scaled ε⁻¹ product below
by 25 and controlling polynomial expressions in Θ by the fifth scaled error term.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterKernelAndPlaceTransforms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem twenty_five_le_kappa_choose_eps (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (hEpsLe10 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (tetrahedralNumber m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (tetrahedralNumber m : ℝ) := by
    have h : 1 ≤ tetrahedralNumber m := by
      unfold tetrahedralNumber
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have hInvEpsPos : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have hKappaEpsLower : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (tetrahedralNumber m : ℝ) :=
    mul_le_mul hKappaEpsLower hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (tetrahedralNumber m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (tetrahedralNumber m : ℝ)) := by ring
  rw [h5]
  linarith

theorem scaled_error_five_mul_poly_le_one (a b : ℕ) : ∃ c : ℕ, ∀ (sc : InfiniteDepthScaling) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    PrimePowerApproximation.lowDigitSum sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ hOneLeTheta (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ hOneLeTheta (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ hOneLeTheta
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have hThetaPowLeTRoot : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos hTPos _
  have hScaleEqInvTRoot : PrimePowerApproximation.lowDigitSum sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg hTPos.le]
  rw [hScaleEqInvTRoot, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end ZetaTheory.Filter
