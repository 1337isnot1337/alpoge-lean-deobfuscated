/- Reading edition
Collects elementary logarithmic inequalities ensuring bit lengths dominate the required
counts, used to find independent annihilator tuples under explicit parameter sizes.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize.BitBudget

theorem dyadic_exponent_lower_bounds {β delta2 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (hDeltaPos3 : 0 < delta2)
    (hPL : 3 * |B| + |C'| + delta2 + 300 / β + 30 ≤ Real.log x) (hLogXLarge : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (hEqOneLe : eq₁ ≤ eq) (hEqGap : (eq : ℝ) - eq₁ ≤ delta2 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (delta2 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have hDivBetaNonneg : 0 ≤ 300 / β := by positivity
  have hAbsBNonneg := abs_nonneg B
  have hAbsCPrimeNonneg := abs_nonneg C'
  have hLPos : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNNonneg : (0 : ℝ) ≤ n := by linarith
  have hRLeNReal : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hGPrimeNonneg : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have hEqNonneg : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) hNNonneg
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left hLogXLarge hNNonneg
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogXLarge hLPos.le) hNNonneg
  have hScaledLSqLeCube : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogXLarge (by positivity)) hNNonneg
  have hNLogYLe : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ hNNonneg
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hLPos.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hLPos.le) hNNonneg
  have hnDeltaLe : (n : ℝ) * delta2 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) hNNonneg
  have hHalfLeLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hEqHalfLe : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left hHalfLeLogTwo hEqNonneg
  have ha : 3 * (n : ℝ) * Real.log Y + (delta2 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have hGPrimeSuccMulRLe : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) hRLeNReal hr0 (by positivity)
  have hNLAbsCPrimeLeNLSq : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hLPos.le) hNNonneg
  have hSumLeEqOneReal : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have hSumLeEqOne : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast hSumLeEqOneReal
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) hSumLeEqOne
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le hSumLeEqOne
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hHalfLeLogTwo hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end ZetaTheory.SieveParams.IndexSize.BitBudget
