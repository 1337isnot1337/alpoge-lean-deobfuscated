/- Reading edition
Establishes CAT(0) midpoint half-distance and quadratic perturbation bounds together with
an associativity criterion and a numerical bound for combining stacked modulus-shift
errors.
-/

module

public import P.Zeta.T.ThresholdModulusLift
import P.Zeta.R.RegularizedFamilyProperties
import P.Zeta.C.CutOutCompatibilityLemmas
import P.Zeta.M.ModulusChangeForApproximants
import P.Zeta.B.BoxAssociativityGramBounds
import P.Zeta.G.GramBoxEstimates
import P.Zeta.R.ReweightAlgebra
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.ZeroEstimates.C.CATZeroBoxDistributivityEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ModulusShiftComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem box_assoc_of_gram_subadditive2 {f g Θ : w.A.M.F} (h : pairing2 f (g ⊞₂ Θ) ≤ pairing2 f g + pairing2 f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := ThreeTermComparison2.dist_box_assoc_sq_le_gram f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem dist_mid_le_half {X : Type} [MetricSpace X] [CompleteCATZeroSpace X] (a b : X) :
    dist (CompleteCATZeroSpace.mid a b) a ≤ dist a b / 2 ∧ dist (CompleteCATZeroSpace.mid a b) b ≤ dist a b / 2 := by
  have h1 := CompleteCATZeroSpace.dist_mid_sq_le a b a
  have h2 := CompleteCATZeroSpace.dist_mid_sq_le a b b
  rw [dist_self, dist_comm a (CompleteCATZeroSpace.mid a b)] at h1
  rw [dist_self, dist_comm b (CompleteCATZeroSpace.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := CompleteCATZeroSpace.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := CompleteCATZeroSpace.mid a b) (y := b)]

theorem dist_sq_mid_perturb_le {X : Type} [MetricSpace X] [CompleteCATZeroSpace X] {a b b' m intermediatePoint : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (CompleteCATZeroSpace.mid a b) a)
    (hb : dist m intermediatePoint ≤ dist (CompleteCATZeroSpace.mid a b) b) (hDistToBPrime : dist intermediatePoint b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (CompleteCATZeroSpace.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, hmMid⟩ := dist_mid_le_half a b
  have hDistMA : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m intermediatePoint b').trans (by linarith [hb.trans hmMid])
  have hc := CompleteCATZeroSpace.dist_mid_sq_le a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have hDistMASq : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have hDistMBSq : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem sqrt_product_le_low_digit_sum_mul_sqrt (hT : isAdmissible2 sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (hPowDvdPow : 0 ≤ d) :
    √((2 * (√s * lowDigitSum sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * lowDigitSum sc 2) + 2 * √(6 * s / sc.T))) ≤
      lowDigitSum sc 3 * √s := by
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT2
  have hTHuge : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with hTEq4
  have e2 : lowDigitSum sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have hLowDigitEq : lowDigitSum sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, hLowDigitEq]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with hWithinBoundsSecond
  set eTwo := T ^ (-((1 / 3 : ℝ) ^ 3)) with hEThree
  set t := T ^ (1 / 1000 : ℝ) with ht
  have hETwoPos : 0 < E2 := Real.rpow_pos_of_pos hTPos _
  have hETwoPos2 : 0 < eTwo := Real.rpow_pos_of_pos hTPos _
  have hETwoLeOne : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT2 (by norm_num)
  have hOneLeT : 1 ≤ t := Real.one_le_rpow hOneLeT2 (by norm_num)
  have hSqrtTMulSelf : √T * √T = T := Real.mul_self_sqrt hTPos.le
  have hSqrtTPos : 0 < √T := Real.sqrt_pos.2 hTPos
  have hThirtySixLeT : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hTHuge
  have hSixLeSqrtT : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hThirtySixLeT
  have hRpowNegHalf : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg hTPos.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hSixDivTLe : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [hRpowNegHalf, div_le_div_iff₀ hTPos hSqrtTPos]
    nlinarith
  have hETwoSq : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [hWithinBoundsSecond, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hSixDivTLeETwoSq : 6 / T ≤ E2 ^ 2 := by
    rw [hETwoSq]
    exact hSixDivTLe.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT2 (by norm_num))
  have hSqrtLeETwo : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt hSixDivTLeETwoSq
      _ = E2 := Real.sqrt_sq hETwoPos.le
  have hSqrtTNonneg : 0 ≤ √t := Real.sqrt_nonneg t
  have hOneLeSqrtT : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hOneLeT
  have hSqrtBound : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtTEq : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
    norm_num
  have hEThreeSq : eTwo ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [hEThree, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hRootGe : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := hTHuge
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hProdLeSq : 48 * (E2 * √t) ≤ eTwo ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT2 (by norm_num)
    have hProductSqBound : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = eTwo ^ 2 := by
      rw [hSqrtTEq, hEThreeSq, hWithinBoundsSecond, ← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (hRootGe.trans hc) hpos
      _ = eTwo ^ 2 := by rw [mul_comm]; exact hProductSqBound
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have hrSq : r ^ 2 = s := Real.sq_sqrt hs0
  have hSqrtScale : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have hSqrtScaleT : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [hSqrtScale]
  rw [hSqrtScaleT] at hd
  have hSqrtDivNonneg : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have hSumNonneg : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have hdLe : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have hrETwoLe : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (hETwoLeOne.trans hOneLeSqrtT) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hProductSqBound : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (eTwo * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * eTwo ^ 2 := mul_le_mul_of_nonneg_left hProdLeSq (by positivity)
      _ = (eTwo * r) ^ 2 := by ring
  calc _ ≤ √((eTwo * r) ^ 2) := Real.sqrt_le_sqrt hProductSqBound
    _ = eTwo * r := Real.sqrt_sq (by positivity)

end ZetaTheory.ModulusShiftComparison
