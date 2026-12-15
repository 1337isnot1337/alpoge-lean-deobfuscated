/- Reading edition
Proves power comparisons with Θ, bounds T by Θ^Θ when T ≤ exp Θ, and derives explicit
lower bounds needed for the moduli N1 and q′.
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

theorem pow_le_theta_rpow_mul {Θ T : ℝ} (hΘ : 0 ≤ Θ) (hTPos4 : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ hTPos4 hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem modulus_lower_bounds {C degree13 offset13 c m κ : ℕ} (hc : (4 * C + 6) * degree13 + 2 * C + 2 * offset13 ≤ c) {sc : InfiniteDepthScaling} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (hTLeExpTheta : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((degree13 : ℝ) / ε) ^ (2 * m) * sc.T ^ offset13 ≤ N₁ ∧
      (N₁ : ℝ) * (degree13 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degree13) * sc.T ^ (2 * offset13) ≤ q' := by
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaPos3 : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hTwoLeTheta : 2 ≤ Θ := by linarith
  have hTPos4 : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTLeThetaPow : sc.T ≤ Θ ^ Θ := le_theta_pow_theta_of_le_exp hΘ hTLeExpTheta
  have hc' : ((4 * C + 6) * degree13 + 2 * C + 2 * offset13 : ℝ) ≤ c := by exact_mod_cast hc
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCoeffNonneg : (0 : ℝ) ≤ degree13 := Nat.cast_nonneg degree13
  have hCastNonneg3 : (0 : ℝ) ≤ offset13 := Nat.cast_nonneg offset13
  have hLeThetaPow : (degree13 : ℝ) ≤ Θ ^ degree13 := nat_cast_le_pow_of_two_le hTwoLeTheta degree13
  constructor
  · have hDivEpsilonEq : (degree13 : ℝ) / ε = degree13 * Θ ^ C := by
      rw [hε, Real.rpow_neg hThetaNonneg, div_inv_eq_mul, Real.rpow_natCast]
    have hDivEpsilonNonneg : 0 ≤ (degree13 : ℝ) / ε := by rw [hDivEpsilonEq]; positivity
    have hA : (degree13 : ℝ) / ε ≤ Θ ^ (C + degree13) := by
      rw [hDivEpsilonEq, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right hLeThetaPow (by positivity)
    have h1 : ((degree13 : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + degree13 : ℕ) : ℝ) * (2 * Θ)) :=
      pow_le_theta_rpow hOneLeTheta hDivEpsilonNonneg hA (by push_cast; linarith)
    have h2 : sc.T ^ offset13 ≤ Θ ^ ((offset13 : ℝ) * Θ) := pow_le_theta_rpow_mul hThetaNonneg hTPos4 hTLeThetaPow offset13
    have hCoeffLeC : 2 * (C : ℝ) + 2 * degree13 + offset13 ≤ c := by nlinarith [mul_nonneg hCNonneg hCoeffNonneg]
    have hExponentLeCTheta : ((C + degree13 : ℕ) : ℝ) * (2 * Θ) + offset13 * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hCoeffLeC) hThetaNonneg]
    calc ((degree13 : ℝ) / ε) ^ (2 * m) * sc.T ^ offset13
        ≤ Θ ^ (((C + degree13 : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((offset13 : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg hTPos4 _) (Real.rpow_nonneg hThetaNonneg _)
      _ = Θ ^ (((C + degree13 : ℕ) : ℝ) * (2 * Θ) + offset13 * Θ) := (Real.rpow_add hThetaPos3 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta hExponentLeCTheta
      _ ≤ N₁ := hN₁
  · have hKappaMulMLe : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP hThetaNonneg]
      linarith
    have g1 : (degree13 : ℝ) ^ (2 * m) ≤ Θ ^ ((degree13 : ℝ) * (2 * Θ)) :=
      pow_le_theta_rpow hOneLeTheta hCoeffNonneg hLeThetaPow (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * degree13) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * degree13)) :=
      pow_le_theta_rpow hOneLeTheta (by positivity) hKappaMulMLe (by norm_num)
    have hTPowLeThetaPow : sc.T ^ (2 * offset13) ≤ Θ ^ (((2 * offset13 : ℕ) : ℝ) * Θ) :=
      pow_le_theta_rpow_mul hThetaNonneg hTPos4 hTLeThetaPow _
    have hCoeffLeC : (4 * C + 6) * (degree13 : ℝ) + 2 * offset13 ≤ c := by linarith
    have hExponentLeCTheta : (degree13 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * degree13) + ((2 * offset13 : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hCoeffLeC) hThetaNonneg,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) hCoeffNonneg) (sub_nonneg.2 hOneLeTheta)]
    have hB : (degree13 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degree13) * sc.T ^ (2 * offset13)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (degree13 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degree13) * sc.T ^ (2 * offset13)
          ≤ Θ ^ ((degree13 : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * degree13))
              * Θ ^ (((2 * offset13 : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg hThetaNonneg _)) hTPowLeThetaPow
              (pow_nonneg hTPos4 _) (mul_nonneg (Real.rpow_nonneg hThetaNonneg _) (Real.rpow_nonneg hThetaNonneg _))
        _ = Θ ^ ((degree13 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * degree13)
              + ((2 * offset13 : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add hThetaPos3, Real.rpow_add hThetaPos3]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta hExponentLeCTheta
    calc (N₁ : ℝ) * (degree13 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degree13) * sc.T ^ (2 * offset13)
        = N₁ * ((degree13 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * degree13) * sc.T ^ (2 * offset13)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end ZetaTheory.Full2.ConeApproximationAssembly.ModulusGrowthBounds

end
