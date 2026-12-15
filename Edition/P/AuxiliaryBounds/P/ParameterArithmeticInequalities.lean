/- Reading edition
Collects elementary real inequalities among scale parameters, such as T ≥ 100 consequences
and polynomial power bounds. It also shows that glued indicator profiles are decreasing.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScaleParams
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem scale_params_basic_bounds (sc : InfiniteDepthScaling) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNonzero
    have h1 := sc.ω.weightSum3
    rw [Finset.not_nonempty_iff_eq_empty.1 hNonzero, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.primeGe P hP) (sc.bounded2 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.depthBound2
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem parameter_chain_bounds {T X R₀ β scale13 K n K₀ : ℝ} (hT : 100 ≤ T) (hX : scale13 * T ^ 3 = X) (hOneLeA6 : 1 ≤ scale13)
    (hR : 1 ≤ R₀) (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) (hK₀ : 0 ≤ K₀)
    (hKZeroLeT : K₀ ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + K₀ * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + scale13⁻¹ / 10 ≤ 7 / 10 * scale13⁻¹ ∧
    (K * n + 1) * X⁻¹ + scale13⁻¹ / 10 ≤ scale13⁻¹ := by
  have hOneLeT18 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have hXSign : 0 < X := by rw [← hX]; positivity
  have hXInv : X⁻¹ = scale13⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * scale13⁻¹ := by
    rw [hXInv]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (scale13⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * scale13⁻¹ := by ring
      _ ≤ 1 / 50 * scale13⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have hLogLe : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have hX1 : 1 ≤ X := by rw [← hX]; exact one_le_mul_of_one_le_of_one_le hOneLeA6 (one_le_pow₀ hOneLeT18)
    have hRZeroLeSq : R₀ ≤ R₀ ^ 2 := by nlinarith
    have hTNonneg : (0 : ℝ) ≤ T := by linarith
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by
      have : 0 ≤ β * T * R₀ := by positivity
      nlinarith
    have h2 : K₀ * N * S * Real.log (2 * S / X⁻¹) ≤ K₀ * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left hLogLe (by positivity)
    have h3 : K₀ * N * S * (2 * S * X) ≤ T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have hProductExpansion : T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) = 144 * (T ^ 7 * R₀ ^ 2 * X) := by
      ring
    have hA : 0 ≤ T ^ 7 * R₀ ^ 2 * X := by positivity
    have e1 : T ^ 7 * R₀ ^ 2 * X ≤ β * (T ^ 7 * R₀ ^ 2 * X) := le_mul_of_one_le_left hA hβ
    have e2 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by
      have a1 : T ^ 3 ≤ T ^ 7 := pow_le_pow_right₀ hOneLeT18 (by norm_num)
      have a2 : T ^ 3 * R₀ ≤ T ^ 7 * R₀ ^ 2 := mul_le_mul a1 hRZeroLeSq (by positivity) (by positivity)
      have a3 : T ^ 7 * R₀ ^ 2 ≤ T ^ 7 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
      have hBetaCubeLeHigherTerm : β * (T ^ 3 * R₀) ≤ β * (T ^ 7 * R₀ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
      nlinarith
    have hScaledTermLeTenPow : (146 : ℝ) * (β * (T ^ 7 * R₀ ^ 2 * X)) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
      have hConstLeTCube : (146 : ℝ) ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢; linarith
      have hB : 0 ≤ β * (T ^ 7 * R₀ ^ 2 * X) := by positivity
      have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 3 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hConstLeTCube hB
    linarith
  · have hk := hNX
    have hy : 0 < scale13⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < scale13⁻¹ := by positivity
    nlinarith

theorem residue_error_le_tenth {T scale13 : ℝ} (hT : 100 ≤ T) (hOneLeA6 : 1 ≤ scale13) :
    4 * hKBound6 (2 * (scale13 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * scale13⁻¹ := by
  have hy0 : 0 < scale13⁻¹ := by positivity
  have hy1 : scale13⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeA6
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvMulT : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := scale13⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (scale13 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have hY4LeY2 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have hU4LeU2 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with htDef2
  have htPos : 0 < t := by positivity
  have htLeOne : t ≤ 1 := by
    have hProd4Le2 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul hY4LeY2 hU4LeU2 (by positivity) (by positivity)
    have hProdSqLe : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [htDef2]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge htPos htLeOne (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [htDef2]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [htDef2]; ring, hInvMulT, mul_one]
  have hTSumBound : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul hY4LeY2 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold hKBound6
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt hTSumBound
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem cubic_parameter_bound {T X R₀ β scale13 N S B : ℝ} (hT : 100 ≤ T) (hX : scale13 * T ^ 3 = X) (hOneLeA6 : 1 ≤ scale13) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (scale13⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have hOneLeT18 : (1 : ℝ) ≤ T := by linarith
  have hBaseLeX : scale13 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT18)
  have hCubeInvEq : 8 * S * N ^ 3 * B / (scale13⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * scale13 ^ 3) := by
    have : scale13 ≠ 0 := by positivity
    field_simp; ring
  rw [hCubeInvEq]
  have h1 : 8 * S * N ^ 3 * B * (1000 * scale13 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have hXSign : 0 ≤ X := by rw [← hX]; positivity
    have hR0Nonneg : 0 ≤ R₀ := by linarith
    have hBetaNonneg : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have hXSign : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

theorem admissible_weights_glue {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsDecreasingProfile n (glue2 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold glue2; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold glue2; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold glue2
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold glue2; funext μ; simp [show ¬ m < j by omega]

end ZeroEstimates.Field.Quantitative2.ScaleParams
