/- Reading edition
Bounds the sum of two logarithmically weighted square root costs by n√(NL) when the
squared logarithmic factor times 10⁵q is at most n².
-/

module
public import P.Zeta.P.PlateauScaleSeparationBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds

theorem plateau_sqrt_cost_le {N L n q z ε o scale20 : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (hZNonneg3 : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (hONonneg : 0 ≤ o) (ho : o ≤ 1) (hThousandLe3 : 1000 ≤ scale20)
    (hnn : 10 ^ 5 * q * scale20 ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * scale20 +
        100 * Real.sqrt (N * L * z) * scale20 ≤ n * Real.sqrt (N * L) := by
  have hLNonneg : (0 : ℝ) ≤ L := by linarith
  have hNNonneg : (0 : ℝ) ≤ N := by linarith
  have hSmallNPos : (0 : ℝ) < n := by linarith
  have hBasicNonneg : (0 : ℝ) ≤ scale20 := by linarith
  have hOneLeSqrtN : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul hLNonneg (n + 1), Real.sqrt_mul (mul_nonneg hNNonneg hLNonneg) z, Real.sqrt_mul hNNonneg L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hTNonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hSSqEq : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have hScaledBasicSqLeNSq : 10 ^ 5 * n * scale20 ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg scale20]
  have hlq : 10 ^ 5 * scale20 ^ 2 ≤ n := by nlinarith
  have hl : scale20 ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * scale20 ≤ n / 316 := by
    have h1 : (Real.sqrt q * scale20) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 hBasicNonneg]
  have hs : s * scale20 ≤ n / 200 := by
    have h1 : (s * scale20) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, hSSqEq]
      nlinarith [sq_nonneg scale20]
    nlinarith [mul_nonneg hs0 hBasicNonneg]
  have ht : t * scale20 ≤ Real.sqrt q * scale20 := mul_le_mul_of_nonneg_right htu hBasicNonneg
  have inner : 40 * scale20 + 10 * (s * scale20) + 100 * (t * scale20) ≤ n := by linarith
  have hBNonneg : 0 ≤ b := by linarith
  have e1 : ε * b * scale20 ≤ 2 * b * scale20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hBNonneg) hBasicNonneg
  have e2 : (o + 1) * scale20 ≤ 2 * b * scale20 :=
    mul_le_mul_of_nonneg_right (by linarith) hBasicNonneg
  have hScaledInner := mul_le_mul_of_nonneg_left inner hBNonneg
  have hTotalLeNB : 10 * (ε * b + b * s + o + 1) * scale20 + 100 * (b * t) * scale20 ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * scale20 + 100 * (a * b * t) * scale20
      = a * (10 * (ε * b + b * s + o + 1) * scale20 + 100 * (b * t) * scale20) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left hTotalLeNB (by linarith)
    _ = n * (a * b) := by ring

end ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds
