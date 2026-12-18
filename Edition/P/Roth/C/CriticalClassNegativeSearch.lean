/- Reading edition
Uses angle representations and assumed Liouville-type lower bounds on unit-circle powers
to find, within an explicit computable range, an index where the critical trigonometric
normal form is negative. It also proves a dense orbit statement on the unit circle.
Warning: `hHalfLe3`, `hgOne2`, and `hSinBound2` each carry two meanings, and the second
meaning does not match the name.
-/

import P.Roth.D.DirichletEquidistributionWindows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace ArithmeticCore.Roth2.Positivity2

open Complex Real

def criticalSearchBound (M a b c g κ : ℕ) : ℕ :=
  16 * κ ^ (M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24)

theorem unit_pow_angle_repr {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ ξ : ℝ, ∀ (m : ℕ) (p : ℤ), l ^ m = exp (↑(2 * π * (m * ξ - p)) * I) := by
  refine ⟨arg l / (2 * π), fun m p => ?_⟩
  have hl' : l = exp (↑(arg l) * I) := by
    have := norm_mul_exp_arg_mul_I l
    rw [hl] at this
    simpa using this.symm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have h1 : (↑(2 * π * (m * (arg l / (2 * π)) - p)) : ℂ) * I =
      m * (↑(arg l) * I) - p * (2 * π * I) := by
    push_cast
    field_simp
  rw [h1, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_nat_mul, ← hl']

theorem norm_exp_I_sub_one_le (θ : ℝ) : ‖exp (↑θ * I) - 1‖ ≤ |θ| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem trig_form_neg_of_small_angle {A B C g₀ θ : ℝ} {b c g q m : ℕ} (hA : 0 < A) (hALe : A ≤ b)
    (hB : |B| ≤ b) (hC : |C| ≤ c) (hg : 0 < g) (hg₀ : 1 / (g : ℝ) ≤ -g₀)
    (hq : g * (72 * b + 32 * c) ≤ q) (hm : m < 2 * q) (hθ : |θ| < 2 * π / q) :
    (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀ < 0 := by
  have hb1 : (1 : ℝ) ≤ b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le hA hALe
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro h; simp [h] at this)
  have hgOne2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hqLower : (g : ℝ) * (72 * b + 32 * c) ≤ q := by exact_mod_cast hq
  have hOneLe : (1 : ℝ) ≤ g * (72 * b + 32 * c) :=
    one_le_mul_of_one_le_of_one_le hgOne2 (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith)
  have hqPos2 : (0 : ℝ) < q := by linarith
  have hmSuccLe : (m : ℝ) + 1 ≤ 2 * q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hThetaBound3 : q * |θ| < 2 * π := by rwa [lt_div_iff₀ hqPos2, mul_comm] at hθ
  have hpi := Real.pi_lt_d2
  have hpAux10 := Real.pi_pos
  have hPiSq2 : π * π < 10 := by nlinarith
  have hqThetaSq : (q * |θ|) ^ 2 ≤ 40 := by
    have := mul_self_le_mul_self (by positivity) hThetaBound3.le
    calc (q * |θ|) ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (2 * π) * (2 * π) := this
      _ ≤ 40 := by nlinarith
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hP : A * m + C ≤ 2 * b * q + c := by
    have : A * m ≤ b * (2 * q) :=
      mul_le_mul hALe (by linarith : (m : ℝ) ≤ 2 * q) hm0 (by positivity)
    linarith [le_abs_self C]
  have hNonneg11 : (0 : ℝ) ≤ 2 * b * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (2 * b * q + c) * (θ ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 hNonneg11)
  have hQuadBound : q * ((2 * b * q + c) * (θ ^ 2 / 2)) ≤ 40 * b + 20 * c := by
    have e : q * ((2 * b * q + c) * (θ ^ 2 / 2)) = (b + c / (2 * q)) * (q * |θ|) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]
    have hHalfLe3 : (c : ℝ) / (2 * q) ≤ c / 2 := by
      apply div_le_div_of_nonneg_left hc0 (by norm_num)
      linarith
    have : (0 : ℝ) ≤ b + c / (2 * q) := by positivity
    have := mul_le_mul_of_nonneg_left hqThetaSq this
    linarith
  have t2 : q * (B * Real.sin θ) ≤ 7 * b := by
    have hs := Real.abs_sin_le_abs (x := θ)
    have : B * Real.sin θ ≤ b * |θ| := by
      calc B * Real.sin θ ≤ |B * Real.sin θ| := le_abs_self _
        _ = |B| * |Real.sin θ| := abs_mul _ _
        _ ≤ b * |θ| := mul_le_mul hB hs (abs_nonneg _) (by positivity)
    have h3 : q * (b * |θ|) ≤ 7 * b := by
      have : (b : ℝ) * (q * |θ|) ≤ b * (2 * π) :=
        mul_le_mul_of_nonneg_left hThetaBound3.le (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left this hqPos2.le
    linarith
  have hqg : q * g₀ ≤ -(72 * b + 32 * c) := by
    have : (72 * b + 32 * c : ℝ) ≤ q * (1 / g) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left hg₀ hqPos2.le
    linarith
  have hsum : q * ((A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀) < 0 := by
    have := mul_le_mul_of_nonneg_left t1 hqPos2.le
    rw [mul_add, mul_add]
    linarith
  by_contra hcon
  have := mul_nonneg hqPos2.le (le_of_not_gt hcon)
  linarith

theorem trig_form_neg_of_sign_angle {A B C θ : ℝ} {a c q m : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A)
    (hC : |C| ≤ c) (hB : 7 * A ≤ |B|) (hq : 18 * a * c + 24 ≤ q) (hm : m < q) (hSignNeg : B * θ < 0)
    (hθ : |θ| < 4 * π / q) : (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ < 0 := by
  have haPos : (0 : ℝ) < a := by exact_mod_cast ha
  have hAPos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hqLower : (18 * a * c + 24 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hqGe : (24 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ 18 * a * c := by positivity
    linarith
  have hqPos2 : (0 : ℝ) < q := by linarith
  have hmSuccLe : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_lt_d2
  have hpAux10 := Real.pi_pos
  have hThetaNe : θ ≠ 0 := by rintro rfl; simp at hSignNeg
  have ht : 0 < |θ| := abs_pos.mpr hThetaNe
  have hThetaBound3 : q * |θ| < 4 * π := by rwa [lt_div_iff₀ hqPos2, mul_comm] at hθ
  have hBAuxBound : B * θ = -(|B| * |θ|) := by
    rcases lt_or_gt_of_ne hThetaNe with h | h
    · have hB0 : 0 < B := by nlinarith
      rw [abs_of_pos hB0, abs_of_neg h]; ring
    · have hB0 : B < 0 := by nlinarith
      rw [abs_of_neg hB0, abs_of_pos h]; ring
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hSinBound2 : B * Real.sin θ ≤ -(|B| * |θ|) + |B| * (|θ| ^ 3 / 6) := by
    have hs := Real.abs_sub_sin_le θ
    have : B * (θ - Real.sin θ) ≥ -(|B| * (|θ| ^ 3 / 6)) := by
      have := abs_le.mp (show |B * (θ - Real.sin θ)| ≤ |B| * (|θ| ^ 3 / 6) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg B))
      linarith [this.1]
    linarith
  have hP : A * m + C ≤ A * q + c := by
    have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ q) hAPos.le
    linarith [le_abs_self C]
  have hNonneg11 : 0 ≤ A * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (A * q + c) * (|θ| ^ 2 / 2) := by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 hNonneg11)
  have hThetaSq : |θ| ^ 2 ≤ 160 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (by positivity) hThetaBound3.le
    have hPiSq2 : π * π < 10 := by nlinarith
    calc |θ| ^ 2 * q ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (4 * π) * (4 * π) := this
      _ ≤ 160 := by nlinarith
  have hqSq : (576 : ℝ) ≤ q ^ 2 := by nlinarith
  have hAbsThetaSq : |θ| ^ 2 ≤ 160 / 576 := hThetaSq.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) hqSq)
  have hHalfLe3 : (q : ℝ) * (A * 7 / 20) ≥ 2 * π * c := by
    have hScaledGe : (18 * a * c : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 18 * a * c by positivity)
      rw [show (18 * a * c : ℝ) * (1 / a) = 18 * c by field_simp] at this
      linarith
    have hQAGe : (q : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_right hqLower hAPos.le
      rw [add_mul] at this
      linarith
    nlinarith
  have hFirstOrderLt : (A * q + c) * |θ| / 2 < 7 * A * (1 - |θ| ^ 2 / 6) := by
    have e1 : (A * q + c) * |θ| / 2 = (A + c / q) * (q * |θ|) / 2 := by field_simp
    have hpos : 0 < A + c / q := by positivity
    have e2 := mul_lt_mul_of_pos_left hThetaBound3 hpos
    have hCOverQLe : (c : ℝ) / q * (2 * π) ≤ A * 7 / 20 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqPos2]; linarith
    have hMulPiLt := mul_lt_mul_of_pos_left hpi hAPos
    have hMulThetaSqLe := mul_le_mul_of_nonneg_left hAbsThetaSq hAPos.le
    rw [e1]
    linarith
  have hB' : 7 * A * (1 - |θ| ^ 2 / 6) ≤ |B| * (1 - |θ| ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have hneg : |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have hExpandEq : (A * q + c) * (|θ| ^ 2 / 2) - |B| * |θ| + |B| * (|θ| ^ 3 / 6) =
      |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) := by ring
  linarith

theorem exists_negative_critical_index {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) {A B C g₀ : ℝ}
    {a b c g κ : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A) (hALe : A ≤ b) (hBLe : |B| ≤ b)
    (hC : |C| ≤ c) (hκ : 1 ≤ κ)
    (hTorsionGap : ∀ q : ℕ, 0 < q → 1 / (κ : ℝ) ^ q ≤ ‖l ^ q - 1‖)
    (hDistGap : ∀ m : ℕ, l ^ m ≠ z → 1 / (κ : ℝ) ^ (m + 1) ≤ ‖l ^ m - z‖)
    (hCase : (0 < g ∧ 1 / (g : ℝ) ≤ -g₀) ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) (M : ℕ) :
    ∃ m, M ≤ m ∧ m ≤ criticalSearchBound M a b c g κ ∧
      (A * m + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀ < 0 := by
  have haPos : (0 : ℝ) < a := by exact_mod_cast ha
  have hAPos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hpi := Real.pi_lt_d2
  have hpAux10 := Real.pi_pos
  obtain ⟨ξ, hξ⟩ := unit_pow_angle_repr hl
  obtain ⟨η, hη⟩ := unit_pow_angle_repr hz
  have hz' : z = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have hzNeZero : z ≠ 0 := by rintro rfl; simp at hz
  have hw : ∀ (m : ℕ) (t : ℤ), l ^ m / z = exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    intro m t
    rw [hξ m t, hz', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  set R := M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24 with hR
  have hPartsLe : ∀ x y u v w : ℕ, R = x + y + u + v + w → x ≤ R ∧ y ≤ R ∧ u ≤ R ∧ v + w ≤ R := by
    intro x y u v w h; omega
  obtain ⟨hfAux, hgOne2, hTailAux, hTailLeR⟩ := hPartsLe _ _ _ _ _ hR
  have hbound : criticalSearchBound M a b c g κ = 2 * (8 * κ ^ R) := by
    simp only [criticalSearchBound, ← hR]; ring
  have hKappaPowPos : 0 < κ ^ R := pow_pos (by omega) R
  obtain ⟨p, q, hqPos2, hqLeBound, hpq, happ⟩ := dirichlet_coprime_approximation ξ (show 0 < 8 * κ ^ R by omega)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hqPos2
  have hKappaPowPosReal : (0 : ℝ) < (κ : ℝ) ^ R := by exact_mod_cast hKappaPowPos
  have hRLtQ : R < q := by
    by_contra hle
    have hk : (κ : ℝ) ^ q ≤ (κ : ℝ) ^ R :=
      pow_le_pow_right₀ (by exact_mod_cast hκ) (not_lt.mp hle)
    have h1 : 1 / (κ : ℝ) ^ R ≤ 1 / (κ : ℝ) ^ q :=
      one_div_le_one_div_of_le (by positivity) hk
    have h2 : ‖l ^ q - 1‖ ≤ 2 * π * |q * ξ - p| := by
      rw [hξ q p]
      calc _ ≤ |2 * π * (q * ξ - p)| := norm_exp_I_sub_one_le _
        _ = _ := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    have h3 : 2 * π * |(q : ℝ) * ξ - p| ≤ 2 * π * (1 / (((8 * κ ^ R : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left happ (by positivity)
    have h4 := (h1.trans (hTorsionGap q hqPos2)).trans (h2.trans h3)
    push_cast at h4
    rw [mul_one_div, div_le_div_iff₀ hKappaPowPosReal (by positivity)] at h4
    nlinarith
  have hApprox29 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt hqReal ?_)
    have : (q : ℝ) ≤ ((8 * κ ^ R : ℕ) : ℝ) := by exact_mod_cast hqLeBound
    linarith
  rcases hCase with ⟨hg, hg₀⟩ | ⟨hg₀, hB⟩
  · obtain ⟨m, hm1, hmLtQ, t, hFracLower, hFracUpper⟩ := exists_index_frac_in_interval hqPos2 hpq hApprox29 q (η - 1 / q)
    refine ⟨m, by omega, by rw [hbound]; omega, ?_⟩
    rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    refine trig_form_neg_of_small_angle (q := q) (m := m) hAPos hALe hBLe hC hg hg₀ (by omega) (by omega) ?_
    have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
      refine abs_lt.mpr ⟨by linarith, ?_⟩
      have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
      linarith
    calc |2 * π * ((m : ℝ) * ξ - t - η)| = 2 * π * |(m : ℝ) * ξ - t - η| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = 2 * π / q := by ring
  · have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hB
      linarith
    have hex : ∃ (m : ℕ) (t : ℤ), m < q ∧ B * (m * ξ - t - η) < 0 ∧
        |(m : ℝ) * ξ - t - η| < 2 / q := by
      rcases lt_or_gt_of_ne hB0 with hBNeg | hBPos
      · obtain ⟨m, -, hmLtQ, t, h1, h2⟩ := exists_index_frac_in_interval hqPos2 hpq hApprox29 0 η
        exact ⟨m, t, by omega, mul_neg_of_neg_of_pos hBNeg (by linarith),
          abs_lt.mpr ⟨by linarith [show (0 : ℝ) < 2 / q by positivity], by linarith⟩⟩
      · obtain ⟨m, -, hmLtQ, t, h1, h2⟩ := exists_index_frac_in_interval hqPos2 hpq hApprox29 0 (η - 2 / q)
        exact ⟨m, t, by omega, mul_neg_of_pos_of_neg hBPos (by linarith),
          abs_lt.mpr ⟨by linarith, by linarith [show (0 : ℝ) < 2 / q by positivity]⟩⟩
    obtain ⟨m, t, hmRange, hSignNeg, hθ⟩ := hex
    set θ : ℝ := 2 * π * (m * ξ - t - η) with hThetaDef
    have hAbsThetaLt : |θ| < 4 * π / q := by
      rw [hThetaDef, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      calc 2 * π * |(m : ℝ) * ξ - t - η| < 2 * π * (2 / q) :=
            mul_lt_mul_of_pos_left hθ (by positivity)
        _ = 4 * π / q := by ring
    have hBAuxBound : B * θ < 0 := by
      rw [hThetaDef, show B * (2 * π * (m * ξ - t - η)) = 2 * π * (B * (m * ξ - t - η)) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) hSignNeg
    have hMainBound := trig_form_neg_of_sign_angle (q := q) ha hA hC hB (by omega) hmRange hBAuxBound hAbsThetaLt
    refine ⟨m, ?_, by rw [hbound]; omega, ?_⟩
    · by_contra hlt
      have hq4 : (4 : ℝ) ≤ q := by
        have : 24 ≤ q := by omega
        exact_mod_cast (show 4 ≤ q by omega)
      have hθπ : |θ| < π := by
        calc |θ| < 4 * π / q := hAbsThetaLt
          _ ≤ π := by rw [div_le_iff₀ hqReal]; nlinarith
      have hThetaNe : θ ≠ 0 := by rintro h; rw [h] at hBAuxBound; simp at hBAuxBound
      have hSinBound2 : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne hThetaNe with h | h
        · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by rw [abs_of_neg h] at hθπ; linarith)
          rw [Real.sin_neg] at this
          linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi h (by rw [abs_of_pos h] at hθπ; exact hθπ)).ne'
      have hPowNeZ : l ^ m ≠ z := by
        intro h
        apply hSinBound2
        have := congrArg Complex.im (hw m t)
        rw [h, div_self hzNeZero, exp_ofReal_mul_I_im] at this
        simpa using this.symm
      have hnorm : ‖l ^ m - z‖ ≤ |θ| := by
        have e : l ^ m - z = (l ^ m / z - 1) * z := by field_simp
        rw [e, norm_mul, hz, mul_one, hw m t]
        exact norm_exp_I_sub_one_le θ
      have h1 := (hDistGap m hPowNeZ).trans (hnorm.trans hAbsThetaLt.le)
      have hk : (κ : ℝ) ^ (m + 1) ≤ (κ : ℝ) ^ M :=
        pow_le_pow_right₀ (by exact_mod_cast hκ) (by omega)
      have hKappaSuccPos : (0 : ℝ) < (κ : ℝ) ^ (m + 1) := by positivity
      rw [div_le_div_iff₀ hKappaSuccPos hqReal] at h1
      have hSixteenKappaLt : (16 * (κ : ℝ) ^ M) < q := by exact_mod_cast (show 16 * κ ^ M < q by omega)
      nlinarith
    · rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hg₀, add_zero]
      exact hMainBound

theorem dense_orbit_unit_circle {l w : ℂ} (hl : ‖l‖ = 1) (hw : ‖w‖ = 1)
    (hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ‖l ^ m - w‖ < ε := by
  obtain ⟨ξ, hξ⟩ := unit_pow_angle_repr hl
  obtain ⟨η, hη⟩ := unit_pow_angle_repr hw
  have hw' : w = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 * π / ε)
  have hOneLeQ0 : 1 ≤ q₀ := by
    have : (0 : ℝ) < q₀ := lt_of_le_of_lt (by positivity) hq₀
    exact_mod_cast this
  set f : ℕ → ℝ := fun q => |q * ξ - round ((q : ℝ) * ξ)| with hf
  have hfPos : ∀ q, 0 < q → 0 < f q := by
    intro q hq
    refine abs_pos.mpr fun h => hlr q hq ?_
    rw [hξ q (round ((q : ℝ) * ξ)), h]
    simp
  obtain ⟨q₁, hq₁, hq1Min⟩ := (Finset.Icc 1 q₀).exists_min_image f ⟨1, by simp [hOneLeQ0]⟩
  have hδ : 0 < f q₁ := hfPos q₁ (by simp at hq₁; omega)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, q, hqPos2, hqLeBound, hpq, happ⟩ := dirichlet_coprime_approximation ξ (show 0 < n + 1 by omega)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hqPos2
  have hApproxLt : |(q : ℝ) * ξ - p| < f q₁ := by
    refine lt_of_le_of_lt happ (lt_of_le_of_lt ?_ hn)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hQ0LtQ : q₀ < q := by
    by_contra hle
    have := hq1Min q (Finset.mem_Icc.mpr ⟨hqPos2, not_lt.mp hle⟩)
    have := round_le ((q : ℝ) * ξ) p
    linarith
  have hApprox29 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt hqReal ?_)
    have : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hqLeBound
    push_cast at this ⊢
    linarith
  obtain ⟨m, -, -, t, h1, h2⟩ := exists_index_frac_in_interval hqPos2 hpq hApprox29 0 (η - 1 / q)
  refine ⟨m, ?_⟩
  have hwq : l ^ m / w = Complex.exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    rw [hξ m t, hw', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have e : l ^ m - w = (l ^ m / w - 1) * w := by field_simp
  rw [e, hwq, norm_mul, hw, mul_one]
  have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
    refine abs_lt.mpr ⟨by linarith, ?_⟩
    have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    linarith
  calc ‖Complex.exp (↑(2 * π * ((m : ℝ) * ξ - t - η)) * I) - 1‖ ≤ |2 * π * ((m : ℝ) * ξ - t - η)| :=
        norm_exp_I_sub_one_le _
    _ = 2 * π * |(m : ℝ) * ξ - t - η| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
    _ ≤ 2 * π * (1 / q₀) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
          (by positivity)
        exact_mod_cast hQ0LtQ.le
    _ < ε := by
        have hQ0PosReal : (0 : ℝ) < q₀ := by exact_mod_cast hOneLeQ0
        rw [mul_one_div, div_lt_iff₀ hQ0PosReal]
        rw [div_lt_iff₀ hε] at hq₀
        linarith

end ArithmeticCore.Roth2.Positivity2
