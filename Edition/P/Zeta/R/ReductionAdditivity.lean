/- Reading edition
Shows that for two elements with uniform path approximations, reduction at most primes
nearly commutes with the sum operation, with error 4o + 1/T.
-/

module
public import P.Zeta.C.CellIndicatorProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ReductionAdditivity
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem reduce_add_close_mostPrimes {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {x x' : w.A.M.F} {o : ℝ} (hx : w.PathApproximation x sc.G sc.G o)
    (hx' : w.PathApproximation x' sc.G sc.G o) :
    sc.ω.ForMostGoodPrimes (1 / sc.T) fun P =>
      dist (w.A.restrictValue P (x ⊞₂ x')) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P x') ≤ 4 * o + 1 / sc.T := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTPos : 0 < sc.T := by linarith
  have hGPos : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
  set S : ℝ := sc.G + 1 with hSDef6
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [hSDef6]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hYZSpec⟩ := w.exists_box_sum_approx hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with hKEq
  have hK : 0 < K := by positivity
  have hRatioLeInvT : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have hNestedDivEq : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left hGPos.le sc.tPowInvPos sc.power_bound
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.lambdaLe
    have hS2 : S ≤ 2 * sc.G := by rw [hSDef6]; linarith
    have hSSqLe : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have hTwiceGLeGCube : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul hSSqLe hTLeG hTPos.le (by positivity)
      nlinarith
    have hTCubeLeGCube : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ hTPos.le hTLeG 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 hTCubeLeGCube (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have hHundredPowLeGPowThirteen : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have hOneLeTPowTwenty : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have hGPowSevenPos : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) hOneLeTPowTwenty
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [hNestedDivEq, div_le_div_iff₀ (mul_pos hK sc.ω.lambda_pos2) hTPos, one_mul, hKEq, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have hScaledProductEq : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [hScaledProductEq]; linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (hYZSpec sc.ω K hK) hRatioLeInvT ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [hKEq]; field_simp; ring
  rw [hsq] at h1
  have hReduceSumDistBound : dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.reduceFiltration_dist_le P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := MetricCone.dist_box_eq_of_compatible x x' y z
  have a3 := MetricCone.dist_box_eq_of_compatible (w.A.restrictValue P y) (w.A.restrictValue P z) (w.A.restrictValue P x) (w.A.restrictValue P x')
  have hReduceYX := w.reduceFiltration_dist_le P y x
  have hReduceZXPrime := w.reduceFiltration_dist_le P z x'
  have t := dist_triangle4 (w.A.restrictValue P (x ⊞₂ x')) (w.A.restrictValue P (y ⊞₂ z))
    (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end ZetaTheory.Full2.ReductionAdditivity
