/- Reading edition
Provides arithmetic inequalities for scale parameters, including root extraction from
power bounds and a square-root estimate combining energy, height and error terms into
Θ^c·s·√M plus an offset.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaleArithmeticBounds

open ZetaTheory.WeightedStepFiberCompatibility

theorem scaled_modulus_le_two_mul {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.scaledModuli a q α ≤ 2 * q α := by
  simp only [PairDecomposition.scaledModuli]
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem le_rpow_inv_of_pow_le4 {Θ T : ℝ} {c n : ℕ} (hΘ : 1 ≤ Θ) (hn : n ≠ 0) (hnc : n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : Θ ^ n ≤ T := (pow_le_pow_right₀ hΘ hnc).trans h
  have h0 : (0 : ℝ) ≤ Θ ^ n := by positivity
  calc Θ = (Θ ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow h0 h1 (by positivity)

theorem quadratic_error_bound {Θ P s M G e₀ δ ε o T : ℝ} {c : ℕ} (hΘ : 2 ≤ Θ) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hsLeFour : s ≤ 4)
    (hM : 0 ≤ M) (ho : 0 ≤ o) (hEZeroNonneg : 0 ≤ e₀) (he₀ : e₀ ≤ 3 * P * s ^ 2 * Real.sqrt M)
    (hG : Real.sqrt G ≤ Θ * Real.sqrt M) (hδ : δ + ε ≤ 5 * Θ * s ^ 2) (hMOverTLeOSq : M / T ≤ o ^ 2)
    (hc : P ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * c)) :
    Real.sqrt (2 * e₀ * Real.sqrt G + e₀ ^ 2 + M / T + 20 * (δ + ε) * M * Θ) ≤
      Θ ^ c * s * Real.sqrt M + o := by
  have hSqrtMSq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hSqrtMNonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hSSqLeSixteen : s ^ 2 ≤ 16 := by nlinarith
  have h1 : 2 * e₀ * Real.sqrt G ≤ 6 * P * Θ * s ^ 2 * M := by
    calc 2 * e₀ * Real.sqrt G ≤ 2 * (3 * P * s ^ 2 * Real.sqrt M) * (Θ * Real.sqrt M) := by
          gcongr
      _ = 6 * P * Θ * s ^ 2 * (Real.sqrt M * Real.sqrt M) := by ring
      _ = 6 * P * Θ * s ^ 2 * M := by rw [Real.mul_self_sqrt hM]
  have h2 : e₀ ^ 2 ≤ 144 * P ^ 2 * s ^ 2 * M := by
    calc e₀ ^ 2 ≤ (3 * P * s ^ 2 * Real.sqrt M) ^ 2 := by gcongr
      _ = 9 * P ^ 2 * s ^ 2 * s ^ 2 * (Real.sqrt M * Real.sqrt M) := by ring
      _ = 9 * P ^ 2 * s ^ 2 * s ^ 2 * M := by rw [Real.mul_self_sqrt hM]
      _ ≤ 9 * P ^ 2 * s ^ 2 * 16 * M := by gcongr
      _ = 144 * P ^ 2 * s ^ 2 * M := by ring
  have h3 : 20 * (δ + ε) * M * Θ ≤ 100 * Θ ^ 2 * s ^ 2 * M := by
    calc 20 * (δ + ε) * M * Θ ≤ 20 * (5 * Θ * s ^ 2) * M * Θ := by gcongr
      _ = 100 * Θ ^ 2 * s ^ 2 * M := by ring
  have hOneLePTheta : 1 ≤ P * Θ := by nlinarith
  have hThetaPowEightLower : (256 : ℝ) ≤ Θ ^ 8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ Θ ^ 8 := by gcongr
  have hK : 6 * P * Θ + 144 * P ^ 2 + 100 * Θ ^ 2 ≤ Θ ^ (2 * c) := by
    have hOneLeThetaSq : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP
    have a1 : P * Θ ≤ P ^ 2 * Θ ^ 2 := by
      calc P * Θ = (P * Θ) * 1 := by ring
        _ ≤ (P * Θ) * (P * Θ) := mul_le_mul_of_nonneg_left hOneLePTheta (by linarith)
        _ = P ^ 2 * Θ ^ 2 := by ring
    have a2 : P ^ 2 ≤ P ^ 2 * Θ ^ 2 := by
      calc P ^ 2 = P ^ 2 * 1 := by ring
        _ ≤ P ^ 2 * Θ ^ 2 := mul_le_mul_of_nonneg_left hOneLeThetaSq (sq_nonneg P)
    have a3 : Θ ^ 2 ≤ P ^ 2 * Θ ^ 2 := by
      calc Θ ^ 2 = 1 * Θ ^ 2 := by ring
        _ ≤ P ^ 2 * Θ ^ 2 := mul_le_mul_of_nonneg_right hP1 (sq_nonneg Θ)
    have hScaledPSqThetaSqLe : 256 * (P ^ 2 * Θ ^ 2) ≤ P ^ 2 * Θ ^ 10 := by
      have : P ^ 2 * Θ ^ 10 = (P ^ 2 * Θ ^ 2) * Θ ^ 8 := by ring
      rw [this]
      have h0 : 0 ≤ P ^ 2 * Θ ^ 2 := by positivity
      calc 256 * (P ^ 2 * Θ ^ 2) = (P ^ 2 * Θ ^ 2) * 256 := by ring
        _ ≤ (P ^ 2 * Θ ^ 2) * Θ ^ 8 := mul_le_mul_of_nonneg_left hThetaPowEightLower h0
    linarith
  have hx : 2 * e₀ * Real.sqrt G + e₀ ^ 2 + M / T + 20 * (δ + ε) * M * Θ ≤
      (Θ ^ c * s * Real.sqrt M + o) ^ 2 := by
    have hSSqMulMNonneg : 0 ≤ s ^ 2 * M := by positivity
    have e1 : (6 * P * Θ + 144 * P ^ 2 + 100 * Θ ^ 2) * (s ^ 2 * M) ≤ Θ ^ (2 * c) * (s ^ 2 * M) :=
      mul_le_mul_of_nonneg_right hK hSSqMulMNonneg
    have e2 : (Θ ^ c * s * Real.sqrt M + o) ^ 2 =
        Θ ^ (2 * c) * (s ^ 2 * M) + 2 * (Θ ^ c * s * Real.sqrt M) * o + o ^ 2 := by
      have hp : (Θ ^ c) ^ 2 = Θ ^ (2 * c) := by rw [← pow_mul, mul_comm]
      calc (Θ ^ c * s * Real.sqrt M + o) ^ 2 = (Θ ^ c) ^ 2 * (s ^ 2 * (Real.sqrt M * Real.sqrt M)) +
            2 * (Θ ^ c * s * Real.sqrt M) * o + o ^ 2 := by ring
        _ = _ := by rw [Real.mul_self_sqrt hM, hp]
    have hCrossTermNonneg : 0 ≤ 2 * (Θ ^ c * s * Real.sqrt M) * o := by positivity
    rw [e2]
    linarith
  calc Real.sqrt (2 * e₀ * Real.sqrt G + e₀ ^ 2 + M / T + 20 * (δ + ε) * M * Θ)
      ≤ Real.sqrt ((Θ ^ c * s * Real.sqrt M + o) ^ 2) := Real.sqrt_le_sqrt hx
    _ = Θ ^ c * s * Real.sqrt M + o := Real.sqrt_sq (by positivity)

end ZetaTheory.WeightedStepFiberCompatibility.ScaleArithmeticBounds
