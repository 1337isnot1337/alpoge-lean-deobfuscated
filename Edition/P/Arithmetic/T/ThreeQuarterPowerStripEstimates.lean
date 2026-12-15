/- Reading edition
Bounds two strip counting expressions by constant multiples of N^(3/4), treating the
ranges B³ ≤ N and N ≤ B³ separately.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2

namespace ShiftedRayBounds

theorem three_quarters_bound_of_fourth_pow {x D N : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N)
    (h : x ^ 4 ≤ D * N ^ 3) : x ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
  have hNPos49 : 0 ≤ N := by linarith
  have hq : (N ^ (3 / 4 : ℝ)) ^ 4 = N ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNPos49]
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow, hq]
  calc x ^ 4 ≤ D * N ^ 3 := h
    _ ≤ (1 + D) ^ 4 * N ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc D ≤ 1 + D := by linarith
        _ ≤ (1 + D) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)

theorem rpow_inv_le_add_sqrt {w : ℝ} {e : ℕ} (hw : 0 ≤ w) (he : 1 ≤ e) (heLeTwo : e ≤ 2) :
    w ^ (1 / e : ℝ) ≤ w + Real.sqrt w := by
  interval_cases e
  · norm_num [Real.sqrt_nonneg]
  · rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    linarith

theorem sqrt_le_one_add_self {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem strip_bound_of_cube_le (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C : ℝ, ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N →
    B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
    1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ C * N ^ (3 / 4 : ℝ) := by
  refine ⟨(2 + 6 * κ) * 2, fun B N e hB hN hBN he heLeTwo => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have hw : 0 ≤ 2 * κ * B := by positivity
  have h1 := rpow_inv_le_add_sqrt hw he heLeTwo
  have h2 := sqrt_le_one_add_self hw
  have hBSqLe2 : B ^ 2 ≤ (1 + 1) * N ^ (3 / 4 : ℝ) := three_quarters_bound_of_fourth_pow zero_le_one hN
    (calc (B ^ 2) ^ 4 = B ^ 8 := by ring
      _ ≤ B ^ 9 := pow_le_pow_right₀ hB (by norm_num)
      _ = (B ^ 3) ^ 3 := by ring
      _ ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hBN 3
      _ = 1 * N ^ 3 := by ring)
  have hBLeSq : B ≤ B ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hB0
  calc 1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ (2 + 6 * κ) * B ^ 2 := by nlinarith
    _ ≤ (2 + 6 * κ) * ((1 + 1) * N ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hBSqLe2 (by linarith)
    _ = _ := by ring

theorem strip_bound_of_le_cube (K1 D K2 offsetConst2 : ℝ) (hD : 0 ≤ D) (hK2 : 0 ≤ K2) (hConst14 : 0 ≤ offsetConst2) :
    ∃ C : ℝ, ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = D * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + offsetConst2 / B) + (K2 * R * N / B ^ 2 + offsetConst2 / B) ^ (1 / e : ℝ)) ≤
        C * N ^ (3 / 4 : ℝ) := by
  set M := max 1 K1 with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K1 ≤ M := le_max_right _ _
  refine ⟨1 + 2 * K2 * (1 + D) + 2 * offsetConst2 + (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * offsetConst2 ^ 2 * M ^ 2)),
    fun B N R e hB hN hNB hBK hR hRAux he heLeTwo => ?_⟩
  have hB0 : 0 < B := by linarith
  have hNPos49 : 0 < N := by linarith
  have hOneLeNPow : 1 ≤ N ^ (3 / 4 : ℝ) := Real.one_le_rpow hN (by norm_num)
  set w := K2 * R * N / B ^ 2 + offsetConst2 / B with hw
  have hw0 : 0 ≤ w := by positivity
  have hBwEq : B * w = K2 * (R * N / B) + offsetConst2 := by
    rw [hw]
    field_simp
  have hy : R * N / B ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
    refine three_quarters_bound_of_fourth_pow hD hN ?_
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow, hRAux]
    calc D * B * N ^ 4 = D * N ^ 3 * (B * N) := by ring
      _ ≤ D * N ^ 3 * (B * B ^ 3) := by gcongr
      _ = D * N ^ 3 * B ^ 4 := by ring
  have hBLeMNSq : B ≤ M * N ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc B ^ 3 ≤ K1 * N ^ 4 := hBK
      _ ≤ M * N ^ 4 := mul_le_mul_of_nonneg_right hKM (by positivity)
      _ ≤ M ^ 3 * N ^ 6 := mul_le_mul (le_self_pow₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M * N ^ 2) ^ 3 := by ring
  have hBSqLe2 : B ^ 2 ≤ M ^ 2 * N ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc (B ^ 2) ^ 3 = (B ^ 3) ^ 2 := by ring
      _ ≤ (M * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (hBK.trans (mul_le_mul_of_nonneg_right hKM (by positivity))) 2
      _ = M ^ 2 * N ^ 8 := by ring
      _ ≤ M ^ 6 * N ^ 9 := mul_le_mul (pow_le_pow_right₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M ^ 2 * N ^ 3) ^ 3 := by ring
  have hDMNonneg : 0 ≤ D * M := mul_nonneg hD (zero_le_one.trans hM1)
  have hRSqLe : R ^ 2 ≤ (1 + D * M) * N := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    calc (R ^ 2) ^ 2 = D * B := by rw [← hRAux]; ring
      _ ≤ D * (M * N ^ 2) := mul_le_mul_of_nonneg_left hBLeMNSq hD
      _ = D * M * N ^ 2 := by ring
      _ ≤ (1 + D * M) ^ 2 * N ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (D * M)]) (by positivity)
      _ = ((1 + D * M) * N) ^ 2 := by ring
  have hX : B * Real.sqrt w ≤
      (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * offsetConst2 ^ 2 * M ^ 2)) * N ^ (3 / 4 : ℝ) := by
    refine three_quarters_bound_of_fourth_pow (by positivity) hN ?_
    have hs : (B * Real.sqrt w) ^ 2 = K2 * R * N + offsetConst2 * B := by
      rw [mul_pow, Real.sq_sqrt hw0, hw]
      field_simp
    calc (B * Real.sqrt w) ^ 4 = (K2 * R * N + offsetConst2 * B) ^ 2 := by rw [← hs]; ring
      _ ≤ 2 * (K2 ^ 2 * R ^ 2 * N ^ 2) + 2 * (offsetConst2 ^ 2 * B ^ 2) := by
          nlinarith [sq_nonneg (K2 * R * N - offsetConst2 * B)]
      _ ≤ 2 * (K2 ^ 2 * ((1 + D * M) * N) * N ^ 2) + 2 * (offsetConst2 ^ 2 * (M ^ 2 * N ^ 3)) := by gcongr
      _ = (2 * K2 ^ 2 * (1 + D * M) + 2 * offsetConst2 ^ 2 * M ^ 2) * N ^ 3 := by ring
  have hsq := mul_le_mul_of_nonneg_left (rpow_inv_le_add_sqrt hw0 he heLeTwo) hB0.le
  have hy' := mul_le_mul_of_nonneg_left hy hK2
  have hScaledEstimate := mul_le_mul_of_nonneg_left hOneLeNPow hConst14
  calc 1 + B * (w + w ^ (1 / e : ℝ)) ≤ 1 + 2 * (B * w) + B * Real.sqrt w := by linarith
    _ = 1 + 2 * (K2 * (R * N / B) + offsetConst2) + B * Real.sqrt w := by rw [hBwEq]
    _ ≤ _ := by linarith

end ShiftedRayBounds
end ArithmeticCore.Deduction2.BinaryValues2
