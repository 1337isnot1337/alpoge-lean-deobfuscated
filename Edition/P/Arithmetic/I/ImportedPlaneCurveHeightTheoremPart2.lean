/- Reading edition
Bounds each affine coordinate on a plane curve of function-field genus at least two. The
proof splits into a direct estimate and a transfer from a weighted model with parameter
28δ⁹.
-/

import P.Arithmetic.E.ExplicitCurveHeightProofsPart2
import P.Arithmetic.E.EffectiveMordellAssemblyPart2

noncomputable section
namespace ArithmeticCore.EffectiveMordell2
open NumberField PlaneModel2
open EffectiveMordell3 (bounded_polynomial_data_reduction ht_nonneg log_abs_discr_nonneg43)

theorem plane_curve_coordinate_height_bound : GenusTwoOrMoreCoordinateBound := by
  intro d δ K _ _ i G H hd hG hLargeHeight hH P hP j
  obtain ⟨N, hDegLeDelta, G', α, β, lam, hD, hS, hPoints⟩ := bounded_polynomial_data_reduction δ K i G H hG hLargeHeight hH
  rw [hd] at hS hPoints
  have hT := weighted_parameter_height_bound (28 * δ ^ 9) N d K hd G' α β lam hD
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans hDegLeDelta
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  have hL := log_abs_discr_nonneg43 K
  have hDeltaLeDeltaMulD : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have hProductNonneg : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ hProductNonneg hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ hProductNonneg hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS hPoints
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' hPoints
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB hProductNonneg
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases hPoints P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hHNonneg hL (pow_nonneg hProductNonneg e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity))) ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [ht_nonneg t]) (by positivity)))

end ArithmeticCore.EffectiveMordell2
