/- Reading edition
Bounds the combined error by 1/m in combined_error_le_inv_m when 1 ≤ k ≤ m, 1 ≤ m*N,
0 ≤ C ≤ k², and 0 ≤ γ ≤ k via |C - γ| + 2*C ≤ 4*m² and factoring out 1/(120*m).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ArithBounds.LatticeRealization

theorem combined_error_le_inv_m (k m : ℕ) (C γ N : ℝ) (hk : 1 ≤ k) (hkLeM : k ≤ m)
    (hmN : 1 ≤ m * N) (hCNonneg : 0 ≤ C) (hC : C ≤ k * k) (hGammaNonneg3 : 0 ≤ γ) (hGammaLeK : γ ≤ k) :
    14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤
      1 / (m : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkLeM
  have hm : 0 < (m : ℝ) := by linarith
  have hN : 0 < N := pos_of_mul_pos_right (one_pos.trans_le hmN) hm.le
  have hX : |C - γ| + 2 * C ≤ 4 * (m : ℝ) ^ 2 := by
    have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩ : C - γ ≤ C + γ ∧ γ - C ≤ C + γ)
    nlinarith
  have e : 14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) =
      (49 / (m * N) + 7 * ((|C - γ| + 2 * C) / m ^ 2)) / (120 * m) := by
    push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) hm, one_mul]
  have h1 : 49 / (m * N) ≤ 49 := div_le_self (by norm_num) hmN
  have h2 : (|C - γ| + 2 * C) / m ^ 2 ≤ 4 := (div_le_iff₀ (by positivity)).2 hX
  nlinarith

end ArithBounds.LatticeRealization
