/- Reading edition
Proves power comparisons with Θ and bounds T by Θ^Θ when T ≤ exp Θ and Θ is at least
100. Given lower bounds for the moduli in terms of Θ, explicit degree, offset and
scale products fit below them.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters

@[expose] public section

noncomputable section

namespace ZetaTheory.Full2.ConeApproximationAssembly.ModulusGrowthBounds

open ZeroEstimates

theorem nat_cast_le_pow_of_two_le {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem pow_le_theta_rpow {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem le_theta_pow_theta_of_le_exp {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have hThetaPos3 : 0 < Θ := by linarith
  have hOneLeLogTheta : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le hThetaPos3]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos hThetaPos3]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem pow_le_theta_rpow_mul {Θ T : ℝ} (hΘ : 0 ≤ Θ) (hTNonneg : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ hTNonneg hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem modulus_lower_bounds {C degreeParam offsetParam c m κ : ℕ} (hc : (4 * C + 6) * degreeParam + 2 * C + 2 * offsetParam ≤ c) {sc : InfiniteDepthScaling} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (hTLeExpTheta : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((degreeParam : ℝ) / ε) ^ (2 * m) * sc.T ^ offsetParam ≤ N₁ ∧
      (N₁ : ℝ) * (degreeParam : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degreeParam) * sc.T ^ (2 * offsetParam) ≤ q' := by
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaPos3 : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hTwoLeTheta : 2 ≤ Θ := by linarith
  have hTNonneg : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTLeThetaPow : sc.T ≤ Θ ^ Θ := le_theta_pow_theta_of_le_exp hΘ hTLeExpTheta
  have hc' : ((4 * C + 6) * degreeParam + 2 * C + 2 * offsetParam : ℝ) ≤ c := by exact_mod_cast hc
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hDegreeNonneg : (0 : ℝ) ≤ degreeParam := Nat.cast_nonneg degreeParam
  have hCastNonneg3 : (0 : ℝ) ≤ offsetParam := Nat.cast_nonneg offsetParam
  have hLeThetaPow : (degreeParam : ℝ) ≤ Θ ^ degreeParam := nat_cast_le_pow_of_two_le hTwoLeTheta degreeParam
  constructor
  · have hDivEpsilonEq : (degreeParam : ℝ) / ε = degreeParam * Θ ^ C := by
      rw [hε, Real.rpow_neg hThetaNonneg, div_inv_eq_mul, Real.rpow_natCast]
    have hDivEpsilonNonneg : 0 ≤ (degreeParam : ℝ) / ε := by rw [hDivEpsilonEq]; positivity
    have hA : (degreeParam : ℝ) / ε ≤ Θ ^ (C + degreeParam) := by
      rw [hDivEpsilonEq, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right hLeThetaPow (by positivity)
    have h1 : ((degreeParam : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + degreeParam : ℕ) : ℝ) * (2 * Θ)) :=
      pow_le_theta_rpow hOneLeTheta hDivEpsilonNonneg hA (by push_cast; linarith)
    have h2 : sc.T ^ offsetParam ≤ Θ ^ ((offsetParam : ℝ) * Θ) := pow_le_theta_rpow_mul hThetaNonneg hTNonneg hTLeThetaPow offsetParam
    have hCoeffLeC : 2 * (C : ℝ) + 2 * degreeParam + offsetParam ≤ c := by nlinarith [mul_nonneg hCNonneg hDegreeNonneg]
    have hExponentLeCTheta : ((C + degreeParam : ℕ) : ℝ) * (2 * Θ) + offsetParam * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hCoeffLeC) hThetaNonneg]
    calc ((degreeParam : ℝ) / ε) ^ (2 * m) * sc.T ^ offsetParam
        ≤ Θ ^ (((C + degreeParam : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((offsetParam : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg hTNonneg _) (Real.rpow_nonneg hThetaNonneg _)
      _ = Θ ^ (((C + degreeParam : ℕ) : ℝ) * (2 * Θ) + offsetParam * Θ) := (Real.rpow_add hThetaPos3 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta hExponentLeCTheta
      _ ≤ N₁ := hN₁
  · have hKappaMulMLe : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP hThetaNonneg]
      linarith
    have g1 : (degreeParam : ℝ) ^ (2 * m) ≤ Θ ^ ((degreeParam : ℝ) * (2 * Θ)) :=
      pow_le_theta_rpow hOneLeTheta hDegreeNonneg hLeThetaPow (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * degreeParam) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * degreeParam)) :=
      pow_le_theta_rpow hOneLeTheta (by positivity) hKappaMulMLe (by norm_num)
    have hTPowLeThetaPow : sc.T ^ (2 * offsetParam) ≤ Θ ^ (((2 * offsetParam : ℕ) : ℝ) * Θ) :=
      pow_le_theta_rpow_mul hThetaNonneg hTNonneg hTLeThetaPow _
    have hCoeffLeC : (4 * C + 6) * (degreeParam : ℝ) + 2 * offsetParam ≤ c := by linarith
    have hExponentLeCTheta : (degreeParam : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * degreeParam) + ((2 * offsetParam : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hCoeffLeC) hThetaNonneg,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) hDegreeNonneg) (sub_nonneg.2 hOneLeTheta)]
    have hB : (degreeParam : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degreeParam) * sc.T ^ (2 * offsetParam)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (degreeParam : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degreeParam) * sc.T ^ (2 * offsetParam)
          ≤ Θ ^ ((degreeParam : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * degreeParam))
              * Θ ^ (((2 * offsetParam : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg hThetaNonneg _)) hTPowLeThetaPow
              (pow_nonneg hTNonneg _) (mul_nonneg (Real.rpow_nonneg hThetaNonneg _) (Real.rpow_nonneg hThetaNonneg _))
        _ = Θ ^ ((degreeParam : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * degreeParam)
              + ((2 * offsetParam : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add hThetaPos3, Real.rpow_add hThetaPos3]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta hExponentLeCTheta
    calc (N₁ : ℝ) * (degreeParam : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degreeParam) * sc.T ^ (2 * offsetParam)
        = N₁ * ((degreeParam : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degreeParam) * sc.T ^ (2 * offsetParam)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end ZetaTheory.Full2.ConeApproximationAssembly.ModulusGrowthBounds

end
