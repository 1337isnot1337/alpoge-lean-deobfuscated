/- Reading edition
Combines the original height bound, selected index cardinality comparison, and logarithmic
error estimate to control the total height after replication by N.
-/

module
public import P.Zeta.P.PlateauScaleSeparationBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds

theorem replicated_plateau_height_le {h N M L P C D baseHeight deltaScaled n T size2 : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * baseHeight) (hEntriesNonneg : 0 ≤ baseHeight) (hDeltaScaledNonneg2 : 0 ≤ deltaScaled)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ size2) (hT : T ^ 6 * size2 * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1) + h) + T ^ 6 * size2) +
        3 * T ^ 6 * size2 ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) := by
  have hNNonneg : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hMNonneg : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have hCNonneg : 0 ≤ C := by linarith
  have hnNonneg : 0 ≤ n := by linarith
  have hFullProductNonneg : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le hNNonneg) hMNonneg) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * baseHeight := by
    have hNPKNonneg : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg hNNonneg hP0) hK0
    have := mul_le_mul_of_nonneg_left hD hNPKNonneg
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * baseHeight) := this
      _ = h * N * M * (1200 * n + 1) * P * baseHeight := by ring
  have hOneLeMFactor : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have hOneLeMKP : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have hNPHNonneg : 0 ≤ N * P * h := mul_nonneg (mul_nonneg hNNonneg hP0) hh.le
    have := mul_le_mul_of_nonneg_left hOneLeMFactor hNPHNonneg
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have hTSixLogNonneg : 0 ≤ T ^ 6 * size2 := mul_nonneg (by positivity) hlg
  have hTSixLogLeScaledH : T ^ 6 * size2 ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hScaledHNonneg : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * size2) + 3 * (T ^ 6 * size2) ≤ h * N * M * (1200 * n + 1) * P := by
    have hNHLeFullProduct : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left hOneLeMKP (mul_nonneg hNNonneg hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * size2) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left hTSixLogLeScaledH hNNonneg
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left hScaledHNonneg hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have hNHNonneg : 0 ≤ N * h := mul_nonneg hNNonneg hh.le
    linarith
  have hE : 0 ≤ baseHeight + n * deltaScaled + n := by nlinarith [mul_nonneg hnNonneg hDeltaScaledNonneg2]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) :=
    mul_nonneg (mul_nonneg hh.le hNNonneg) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (baseHeight + n * deltaScaled + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (baseHeight + n * deltaScaled + n)) =
        h * N * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) =
        h * N * (10 ^ 12 * (C + 1) * (baseHeight + n * deltaScaled + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have hDeltaSumBound : baseHeight + 1202 * n * C * (deltaScaled + 1) + 2 ≤ 1562500 * (C + 1) * (baseHeight + n * deltaScaled + n) := by
    nlinarith [mul_nonneg hCNonneg hEntriesNonneg, mul_nonneg (mul_nonneg hnNonneg hCNonneg) hDeltaScaledNonneg2, mul_nonneg hnNonneg hDeltaScaledNonneg2,
      mul_nonneg hnNonneg hCNonneg]
  have hfin := mul_le_mul_of_nonneg_left hDeltaSumBound hFullProductNonneg
  have hDeltaProductEq : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1))) =
      1202 * n * C * (deltaScaled + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have hNestedProductBound : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1) + h) +
      T ^ 6 * size2) + 3 * T ^ 6 * size2 = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1))) + N * (P * h) +
      (N * (T ^ 6 * size2) + 3 * (T ^ 6 * size2)) := by ring
  have hFullProductSumEq : h * N * M * (1200 * n + 1) * P * (baseHeight + 1202 * n * C * (deltaScaled + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * baseHeight + 1202 * n * C * (deltaScaled + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [hNestedProductBound, hDeltaProductEq]
  linarith

end ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds
