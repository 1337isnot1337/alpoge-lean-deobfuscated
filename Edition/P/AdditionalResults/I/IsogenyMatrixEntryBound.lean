/- Reading edition
Proves that integer 2×2 matrices relating two points of bounded height in the upper
half-plane with bounded determinant have all entries bounded polynomially in the height
and determinant bounds.
-/

import Mathlib
import P.AdditionalResults.M.ModularBranchCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

open ModularUnlikelyIntersections

theorem IsogenyEntryBound.real_ceiling_bound {B X a b c d x y u v : ℝ} (hB : 1 ≤ B) (hX : 1 ≤ X) (hy : 1 / 2 ≤ y) (hx : |x| ≤ B)
    (hWitness : 1 / 2 ≤ v) (hu : |u| ≤ B) (h1 : a * x + b = u * (c * x + d) - v * (c * y))
    (h2 : a * y = u * (c * y) + v * (c * x + d)) (h3 : a * d - b * c ≤ X)
    (h4 : (c = 0 ∧ |a| ≤ X ∧ |d| ≤ X) ∨ 1 ≤ |c|) :
    |c| ≤ 2 * X ∧ |a| ≤ 4 * B * X ∧ |d| ≤ 4 * B * X ∧ |b| ≤ 7 * B ^ 2 * X := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p - x * c := ⟨d + x * c, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, a = q + u * c := ⟨a - u * c, by ring⟩
  obtain rfl : b = u * p - v * y * c - x * (q + u * c) := by linarith
  have h5 : |c| ≤ 2 * X ∧ |p| ≤ 2 * X ∧ |q| ≤ 2 * X ∧ v * y * |c| ≤ X := by
    rcases h4 with ⟨rfl, h4, h5⟩ | h4
    · simp only [mul_zero, add_zero, sub_zero, abs_zero] at h4 h5 ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have e1 : q * y = v * p := by linarith
    have e2 : 0 ≤ p * q := le_of_mul_le_mul_right (a := y) (by
      rw [zero_mul, mul_assoc, e1, mul_left_comm]; exact mul_nonneg (by linarith) (mul_self_nonneg p))
      (by linarith)
    have e3 : p * q + v * y * (|c| * |c|) ≤ X := by rw [abs_mul_abs_self]; linarith
    have eventually_chart_bound : 1 / 4 ≤ v * y := by nlinarith
    have hVyLe : v * y ≤ v * y * |c| := le_mul_of_one_le_right (by linarith) h4
    have hVyAbsLe : v * y * |c| ≤ v * y * (|c| * |c|) := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by linarith) h4
    have hYLe : y ≤ 2 * X := by nlinarith
    have hVLe : v ≤ 2 * X := by nlinarith
    have hProdLeY := mul_le_mul (by linarith : p * q ≤ X) hYLe (by linarith) (by linarith)
    have hProdLeV := mul_le_mul (by linarith : p * q ≤ X) hVLe (by linarith) (by linarith)
    rw [mul_assoc, e1] at hProdLeY
    rw [mul_right_comm, mul_comm p, ← e1] at hProdLeV
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right eventually_chart_bound (mul_self_nonneg |c|)],
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p]) (by linarith),
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q]) (by linarith), by linarith⟩
  have m : ∀ {s t T : ℝ}, |s| ≤ B → |t| ≤ T → |s * t| ≤ B * T := fun h h' =>
    (abs_mul _ _).trans_le (mul_le_mul h h' (abs_nonneg _) (by linarith))
  have h6 : X ≤ B * X := le_mul_of_one_le_left (by linarith) hB
  have h7 : |q + u * c| ≤ 4 * B * X := (abs_add_le _ _).trans (by linarith [m hu h5.1, h5.2.2.1])
  refine ⟨h5.1, h7, (abs_sub _ _).trans (by linarith [m hx h5.1, h5.2.1]), (abs_sub _ _).trans ?_⟩
  have hAbsSub := abs_sub (u * p) (v * y * c)
  rw [abs_mul (v * y), abs_of_nonneg (by positivity : 0 ≤ v * y)] at hAbsSub
  linarith [m hu h5.2.1, m hx h7, h5.2.2.2, mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ B)]

theorem isogeny_entry_bound_holds : IsogenyEntryBound := by
  rintro B X z w g hB hX h1 h2 h3 h4 ⟨h5, h6⟩ h7
  rw [Matrix.det_fin_two] at h5 h7
  obtain ⟨e1, e2, e3, eventually_chart_bound⟩ := IsogenyEntryBound.real_ceiling_bound (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1) hB hX h1 h2 h3 h4
    (by simpa using congrArg Complex.re h6) (by simpa using congrArg Complex.im h6) (by exact_mod_cast h7) (by
      by_cases h : g 1 0 = 0
      · rw [h, mul_zero, sub_zero] at h5 h7
        rw [← abs_of_pos h5, abs_mul] at h7
        have f1 := le_mul_of_one_le_right (abs_nonneg (g 0 0)) (Int.one_le_abs (right_ne_zero_of_mul h5.ne'))
        have f2 := le_mul_of_one_le_left (abs_nonneg (g 1 1)) (Int.one_le_abs (left_ne_zero_of_mul h5.ne'))
        exact .inl ⟨by simp [h], le_trans (by exact_mod_cast f1) h7, le_trans (by exact_mod_cast f2) h7⟩
      · exact .inr (by exact_mod_cast Int.one_le_abs h))
  have hAbsSub : X ≤ B * X := le_mul_of_one_le_left (by linarith) hB
  have hBXLe : B * X ≤ B * (B * X) := le_mul_of_one_le_left (by linarith) hB
  have hBBXLe : B * (B * X) ≤ B * (B * X) * X := le_mul_of_one_le_right (by linarith) hX
  simp only [Fin.forall_fin_two]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end EffectiveZilberPink
