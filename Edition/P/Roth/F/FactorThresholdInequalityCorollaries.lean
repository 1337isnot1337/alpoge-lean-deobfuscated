/- Reading edition
Applies factor parameter conditions and the threshold inequality to deduce nonnegativity
and normalized upper bounds for the energy and height terms.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem factor_threshold_energy_bound (hMain39 : factorThresholdInequality) {n d k r K h e t₀ : ℕ} {κ β height11 la lm upperBound9 G J lam s : ℝ}
    (hG : factorParameterConditions n d k r K h e t₀ (κ + β) β) (hlH : 0 < height11) (hIndexJ : J = 4 * ((d : ℝ) + 2) * height11)
    (hLamLowerBound : lam = height11 / J) (hs : s = 1 / ((K : ℝ) + e)) (hLaNonneg : 0 ≤ la) (hla : 2 * k * la ≤ height11) (hLogNormAux : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * height11) (hlu : height11 - la ≤ upperBound9) (hGBound16 : lm - la - (d - κ) * height11 + 3 / 2 * β * height11 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11)) + 1 / k ≤
        (K * upperBound9 + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, hFourLeK2, hn, -, -, hParamAux, hdk, hrk, -, hdt, -, -, hnr, -, hTorusLow⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hFourLe14 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hFourLeK2
  have hKeLe : (K : ℝ) + e ≤ k := by exact_mod_cast hParamAux
  have hdLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hkPos : (0 : ℝ) < k := by linarith
  have hTwoRSqLe : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hThreeLeT : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hJPos : 0 < J := by rw [hIndexJ]; positivity
  have hLamEq8 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hLamLowerBound, hIndexJ]; field_simp
  have hLamNonneg : 0 ≤ lam := by rw [hLamEq8]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) hKeLe
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrLeK : (r : ℝ) ≤ k := by nlinarith
  have hInvKLe : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have hBetaNonneg : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ hkPos]
    nlinarith
  have hRatioNonneg : 0 ≤ la / height11 := div_nonneg hLaNonneg hlH.le
  have hη : la / height11 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have hRatioLeHalfBeta : la / height11 ≤ β / 2 := by
    calc la / height11 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have hRatioLeHalfS : la / height11 ≤ s / 2 := by
    calc la / height11 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have hLmRatioNonneg : 0 ≤ lm / height11 := div_nonneg hLogNormAux hlH.le
  have hM : lm / height11 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have hScaleLe : (1 - la / height11) * height11 ≤ upperBound9 := by
    have : (1 - la / height11) * height11 = height11 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / height11 - la / height11 - (d - (κ + β)) + β / 2) * height11 ≤ G := by
    have : (lm / height11 - la / height11 - (d - (κ + β)) + β / 2) * height11 = lm - la - (d - κ) * height11 + 3 / 2 * β * height11 := by
      field_simp; ring
    rw [this]; exact hGBound16
  have hMain := hMain39 d K e t₀ k (κ + β) β (la / height11) s height11 (lm / height11) upperBound9 G (by omega) hs hRatioNonneg hRatioLeHalfBeta hRatioLeHalfS hlH.le hLmRatioNonneg
    hM ht₀ (by exact_mod_cast hkPos) hScaleLe hG' hTorusLow
  have hSDNonneg : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg hLamNonneg ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ hJPos]
    have hLamJ : lam * J = height11 := by rw [hLamLowerBound]; field_simp
    have hInvKJ : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * height11 / k := by rw [hIndexJ]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11)) + 1 / k) * J =
        (1 + s) * (K + e) * height11 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11) * height11 + 4 * ((d : ℝ) + 2) * height11 / k := by
      rw [add_mul, hInvKJ]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / height11)) := by ring
      rw [this, hLamJ]; ring
    rw [this]
    exact hMain

theorem factor_height_term_bound {n d k r K h e t₀ : ℕ} {κ β height11 lx ly J lam s : ℝ} (hG : factorParameterConditions n d k r K h e t₀ κ β)
    (hlH : 0 < height11) (hLxGe2 : height11 ≤ lx) (hLogSplit3 : height11 ≤ ly) (hIndexJ : J = 4 * ((d : ℝ) + 2) * height11) (hLamLowerBound : lam = height11 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, hFourLeK2, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hFourLe14 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hFourLeK2
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hdLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hJPos : 0 < J := by rw [hIndexJ]; positivity
  have hLamEq8 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hLamLowerBound, hIndexJ]; field_simp
  have hLamNonneg : 0 ≤ lam := by rw [hLamEq8]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsLeQuarter : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hFourLe14
  refine ⟨mul_nonneg hLamNonneg (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hLamLowerBound]; exact div_le_div_of_nonneg_right hLxGe2 hJPos.le
  have hy : lam ≤ ly / J := by rw [hLamLowerBound]; exact div_le_div_of_nonneg_right hLogSplit3 hJPos.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hMulLe : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hScaledSLeQuarter : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hsLeQuarter (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hdLeK
      _ = 1 * lam := by rw [hLamEq8, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg
  push_cast at hx3 hMulLe ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end ArithmeticCore.Roth2
