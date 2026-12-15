/- Reading edition
Bounds the associativity defect of box addition by Gram differences, identifies distance
from zero with the norm, and verifies explicit numerical inequalities converting the
three-term bound into a power of T.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ThreeTermComparison2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}


theorem dist_box_assoc_sq_le_gram (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (pairing2 f (g ⊞₂ Θ) - pairing2 f g - pairing2 f Θ) := by
  have h1 := normOf_box_sq (f ⊞₂ g) Θ
  have h2 := normOf_box_sq f (g ⊞₂ Θ)
  have h3 := normOf_box_sq f g
  have h4 := normOf_box_sq g Θ
  have hd := dist_sq_eq_norm_sq_sub_inner ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have hInnerSumFG := inner_box_left_of_compatible ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have hInnerFFG := inner_box_left_of_compatible f (f ⊞₂ g) Θ
  have hGramFG := MetricCone2.gram_box_self_right f g
  have hInnerGThetaFG := inner_box_left_of_compatible (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have hInnerFGG := inner_box_left_of_compatible (f ⊞₂ g) g Θ
  have hGramGF := MetricCone2.gram_box_self_right g f
  have hGramThetaG := MetricCone2.gram_box_self_right Θ g
  rw [box_comm g f] at hGramGF
  rw [box_comm Θ g] at hGramThetaG
  have c1 := inner_comm ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := inner_comm ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have hCommGThetaFG := inner_comm (g ⊞₂ Θ) (f ⊞₂ g)
  have hCommFGG := inner_comm (f ⊞₂ g) g
  have hCommGThetaTheta := inner_comm (g ⊞₂ Θ) Θ
  have hCommGF := inner_comm g f
  have hCommThetaG := inner_comm Θ g
  nlinarith

theorem dist_zero_eq_normFromZero (y : w.A.M.F) : dist 0 y = norm2 y := by
  have h := dist_self_box (0 : w.A.M.F) y
  rwa [zero_box] at h

theorem norm_le_norm_add_dist2 (y y' : w.A.M.F) : norm2 y ≤ norm2 y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [dist_zero_eq_normFromZero, dist_zero_eq_normFromZero, dist_comm y' y] at h
  exact h

theorem gram_sub_gram_le (x y y' : w.A.M.F) :
    pairing2 x y - pairing2 x y' ≤ dist y y' * (2 * norm2 x + norm2 y + norm2 y') := by
  have e1 := dist_sq_eq_norm_sq_sub_inner x y
  have e2 := dist_sq_eq_norm_sq_sub_inner x y'
  have t1 : dist x y ≤ norm2 x + norm2 y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, dist_zero_eq_normFromZero, dist_zero_eq_normFromZero] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have hTriangle : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := norm_le_norm_add_dist2 y y'
  have hNormDiff := norm_le_norm_add_dist2 y' y
  rw [dist_comm y' y] at hNormDiff
  have hDistXYNonneg := dist_nonneg (x := x) (y := y)
  have hDistXYPNonneg := dist_nonneg (x := x) (y := y')
  have hDistYYPNonneg := dist_nonneg (x := y) (y := y')
  have hNormXNonneg := normOf_nonneg x
  have hn1 := normOf_nonneg y
  have hn2 := normOf_nonneg y'
  have hDistLeNorms : dist x y' ≤ norm2 x + norm2 y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, dist_zero_eq_normFromZero, dist_zero_eq_normFromZero] at this
  have key : 2 * (pairing2 x y - pairing2 x y') = (norm2 y ^ 2 - norm2 y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have hSqDiffY : norm2 y ^ 2 - norm2 y' ^ 2 ≤ dist y y' * (norm2 y + norm2 y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have hSqDiffDist : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg hDistXYPNonneg hDistXYNonneg)]
  have hProdLe : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * norm2 x + norm2 y + norm2 y') :=
    mul_le_mul_of_nonneg_left (by linarith) hDistYYPNonneg
  nlinarith [mul_nonneg hDistYYPNonneg hNormXNonneg, mul_nonneg hDistYYPNonneg hn1, mul_nonneg hDistYYPNonneg hn2]

theorem fixed_by_stabilizer_of_determined_by {Γ Δ : Type} {Y : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy Y Z) {y : w.A.M.F} (hy : Invariant2 Y y) :
    Invariant2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem quadratic_error_bound (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have hTLower : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hTPos4 _
  have hP8Eq : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hSqrtIdentity : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← hP8Eq, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 hTPos4.le, Real.sqrt_one]
  have hSqrtTPos : 0 < √T := Real.sqrt_pos.2 hTPos4
  have hSqrtTMulSelf : √T * √T = T := Real.mul_self_sqrt hTPos4.le
  have hSqrtEq : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← hSqrtIdentity]
    field_simp
    nlinarith [hSqrtTMulSelf]
  have hPLe : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [hP8Eq, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact hTLower
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have hSqrtAux2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hP4LeP2 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hPowEightLeFour : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [hP8Eq]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have hDivEq : 36 / √T = 36 * (1 / √T) := by ring
    have hInvTSq : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [hP8Eq]
    rw [e1, e2, hDivEq, hSqrtEq, hInvTSq, hSqrtIdentity]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have hErrorBound16 : 14 / T = 14 * p ^ 8 := by rw [hP8Eq]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem partition_error_le_neg_rpow (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := quadratic_error_bound T hT
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have hSqrtIdentity : √T * √T = T := Real.mul_self_sqrt hTPos4.le
  have hSqrtTPos : 0 < √T := Real.sqrt_pos.2 hTPos4
  have hSixOverTMulSqrt : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hTPos4.ne' hSqrtTPos.ne']
    linear_combination 36 * hSqrtIdentity
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← hSixOverTMulSqrt]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hErrorBound16 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem scale_conditions_of_valid {sc : InfiniteDepthScaling} {Q : ℕ} (hT : isAdmissible2 sc) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨hTenPowLeT, -, hELeInvTPow⟩ := hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTenPowLeT
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hHundredLeT : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hTenPowLeT
  clear hTenPowLeT
  refine ⟨hHundredLeT, ?_, ?_⟩
  · have hTNegPowEqInv : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hTPos4.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hTNegPowEqInv] at hELeInvTPow
    have hHundredLeTPow : (100 : ℝ) ≤ sc.T ^ 18 := le_trans hHundredLeT (le_self_pow₀ hOneLeT5 (by norm_num))
    have hTPowTwentyPos : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hELeInvTPow hTPowTwentyPos.le
      rwa [inv_mul_cancel₀ hTPowTwentyPos.ne'] at this
    rw [le_div_iff₀ hTPos4]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.tPowInvPos, pow_pos hTPos4 2, pow_pos hTPos4 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt hTPos4.le
    have hSqrtAux2 : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) hTPos4.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hSqrtAux2 (Real.sqrt_nonneg sc.T)]

end ZetaTheory.PrimePowerApproximation.ThreeTermComparison2
