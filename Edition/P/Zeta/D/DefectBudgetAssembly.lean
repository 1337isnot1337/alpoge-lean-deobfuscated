/- Reading edition
Combines nonnegativity hypotheses, a defect bound and a radical decomposition to prove
that an aggregate weighted defect plus h is at most an explicit main term plus a constant
multiple of h·M·(r'+1)·N·(E+n²).
-/

module

public import P.Zeta.S.SplitProfileApproximationData

@[expose] public section

namespace ZetaTheory.SieveParams.Sieve.DefectBudget

theorem combined_defect_budget_le {h N M n r r' ρ delta2 C₁ C₃ E D delta3 totalWeight3 weightW weightWPrime S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (hRPrimeLe3 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (hDeltaNonneg6 : 0 ≤ delta2) (hC₁ : 0 ≤ C₁) (hCThreeNonneg4 : 0 ≤ C₃)
    (hE : 0 ≤ E) (hLNonneg5 : 0 ≤ L) (hOneLeL4 : L ≤ 1)
    (hD : D ≤ h * delta3 * (eq * L) + delta2 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (hSMulEq : S * delta3 = totalWeight3) (hSumEq32 : weightW + weightWPrime = totalWeight3)
    (hWNonneg2 : 0 ≤ weightW) (hWLe9 : weightW ≤ M * (r' + 1) * r) (hWpNonneg : 0 ≤ weightWPrime) (hWp : weightWPrime ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (hOneLeE4 : eq - e' ≤ 3 * r' + 2 * n) (hEABound : eA ≤ eq) (heLeA : eq - eA ≤ (delta2 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (delta2 * r + 1) + h - h * weightW * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * weightWPrime) * (eA * L) +
        ((6 * A + 11 + 2 * delta2) + C₁ * (A + 2) * (delta2 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have hMNonneg : 0 ≤ M := by linarith
  have hNNonneg : 0 ≤ N := by linarith
  have hnNonneg : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have hSqLe : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg hMNonneg hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh hMNonneg) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB hNNonneg
  have h1 : S * D ≤ h * (weightW + weightWPrime) * (eq * L) + delta2 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ delta2 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hDeltaNonneg6 hh) hMNonneg) hF
    calc S * D ≤ S * (h * delta3 * (eq * L) + delta2 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * delta3) * (eq * L) + S * (delta2 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * delta3) * (eq * L) + (r' + 1) * (delta2 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (weightW + weightWPrime) * (eq * L) + delta2 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [hSMulEq, ← hSumEq32]; ring
  have h2 : h * weightW * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) hOneLeL4
      linarith
    have a2 : weightW ≤ M * (r' + 1) * n := hWLe9.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * weightW * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) hLNonneg5)
            (mul_nonneg hh (mul_nonneg hMr hnNonneg))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * weightWPrime * ((eq - eA) * L) ≤ (delta2 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (delta2 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) hOneLeL4
      linarith
    have a2 : weightWPrime ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * weightWPrime * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((delta2 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) hLNonneg5)
            (mul_nonneg hh (mul_nonneg hMr hnNonneg))
      _ = (delta2 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (delta2 * r + 1) ≤
      C₁ * (A + 2) * (delta2 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : delta2 * r + 1 ≤ (delta2 + 1) * n := by
      have : delta2 * r ≤ delta2 * n := mul_le_mul_of_nonneg_left hrn hDeltaNonneg6
      linarith
    have a0 : 0 ≤ delta2 * r + 1 := by have := mul_nonneg hDeltaNonneg6 hr; linarith
    have a3 : ρ * (delta2 * r + 1) ≤ (A + 2) * n * ((delta2 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) hnNonneg)
    calc C₁ * h * (M * (r' + 1)) * ρ * (delta2 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (delta2 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((delta2 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (delta2 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have hMainLe : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg hCThreeNonneg4 hh) hMr) hNNonneg)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + delta2) + C₁ * (A + 2) * (delta2 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ delta2 + 1)
    have := mul_nonneg hCThreeNonneg4 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqLe hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 hNNonneg
  have e2 := mul_le_mul_of_nonneg_left h2 hNNonneg
  have hMulThree := mul_le_mul_of_nonneg_left h3 hNNonneg
  have hMulFour := mul_le_mul_of_nonneg_left h4 hNNonneg
  have hMulFive := mul_le_mul_of_nonneg_left h5 hNNonneg
  linarith

end ZetaTheory.SieveParams.Sieve.DefectBudget
