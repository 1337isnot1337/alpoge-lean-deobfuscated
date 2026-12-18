/- Reading edition
By pigeonhole on d+1 iterates of 4z/(1+z)², bounds infinite places by exp(3d+1),
turning radical ≤ (1-δ)ht (ht ≥ 5, 0 ≤ δ ≤ 1) into δht/2^(d+2) - (7d+5) ≤ ht - radical.
-/

import P.ExplicitBounds.Q.QuadraticTransformHeightComparison
import P.ExplicitBounds.Q.QuadraticTransformRadicalBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module

section Complex

private theorem norm_rational_map (z : ℂ) : ‖quadraticTransform z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [quadraticTransform]

private theorem norm_mul_le_of_large {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖quadraticTransform z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_rational_map, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem norm_le_of_small {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖quadraticTransform z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_rational_map, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem iterate_norm_mul_le_pow {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖quadraticTransform^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have hOneLePow16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using norm_mul_le_of_large (by linarith)
  | succ m ih =>
    intro hm
    have hInductionBound := ih (by omega)
    have hPowSuccMulLe : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have hIterateNormLeHalf : ‖quadraticTransform^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖quadraticTransform (quadraticTransform^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖quadraticTransform^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact norm_le_of_small hIterateNormLeHalf
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem later_iterate_norm_le {d i j : ℕ} {z : ℂ} (hij : i < j) (hJLeIAddD : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖quadraticTransform^[i] z‖) : ‖quadraticTransform^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := iterate_norm_mul_le_pow hi m (by omega)
  have hPowSuccLe : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have hOneLePow16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem two_mul_pow_le_exp (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem semiconj_rational_map {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ quadraticTransform quadraticTransform := fun X => by
  simp [quadraticTransform, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem infinite_place_iterate_eq_norm (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (quadraticTransform^[k] x) = ‖quadraticTransform^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (semiconj_rational_map w.embedding).iterate_right k x]

variable [NumberField F]

private theorem ne_zero_one_neg_one_of_height {X : F} (h : 5 ≤ StatementData.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold StatementData.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem card_infinite_places_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem exists_bounded_iterate (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (quadraticTransform^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, hijNe, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (card_infinite_places_le_finrank (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i hijNe.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hijNe.symm)
  have hi := hg i
  have hj := hg j
  rw [infinite_place_iterate_eq_norm] at hi hj
  rw [← heq] at hj
  exact (later_iterate_norm_le (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem iterate_height_radical_bounds (x : F) (hx : 5 ≤ StatementData.ht x) (k : ℕ) :
    StatementData.ht x ≤ StatementData.ht (quadraticTransform^[k] x) ∧
      StatementData.ht (quadraticTransform^[k] x) + 5 ≤ 2 ^ k * (StatementData.ht x + 5) ∧
      StatementData.ht x - StatementData.logarithmicRadical2 x - 7 * k ≤
        StatementData.ht (quadraticTransform^[k] x) - StatementData.logarithmicRadical2 (quadraticTransform^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, hHeightUpperBound, hGapLe⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_one_neg_one_of_height (hx.trans hle)
    have hH := quadraticTransform_height_bounds _ hm1
    have hN := quadraticTransform_radical_le _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem rescaled_height_gap_bound {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (hDeltaNonneg : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (hGapLe : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hTwoPowKLeTwoPowD : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have hHUpper : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right hTwoPowKLeTwoPowD (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg hDeltaNonneg (by linarith : 0 ≤ h)]

theorem exists_archimedean_normalization {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (hDeltaNonneg : 0 ≤ δ) (hDeltaLeOne : δ ≤ 1) (hRadicalLe : StatementData.logarithmicRadical2 x ≤ (1 - δ) * StatementData.ht x)
    (hx : 5 ≤ StatementData.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      StatementData.ht x ≤ StatementData.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * StatementData.ht X - (7 * finrank ℚ F + 5) ≤
        StatementData.ht X - StatementData.logarithmicRadical2 X := by
  obtain ⟨k, hk, hw⟩ := exists_bounded_iterate x
  obtain ⟨hle, hHeightUpperBound, hGapLe⟩ := iterate_height_radical_bounds x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_one_neg_one_of_height (hx.trans hle)
  exact ⟨quadraticTransform^[k] x, h0, h1, fun w => (hw w).trans (two_mul_pow_le_exp _), hle,
    rescaled_height_gap_bound hk hDeltaNonneg hx hRadicalLe hHeightUpperBound hGapLe⟩

end ArithBounds.NumberFieldReduction2
