/- Reading edition
Decomposes real and imaginary parts of β, splits the Möbius relation into components, and
proves entries of an integer matrix relating two points in the fundamental region are
O(X²).
-/

import Mathlib
import P.AdditionalResults.M.MonomialSpansAndCountingStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.Diophantine2

open Metric

theorem exp_two_pi_i_mem_unit_ball {u : ℂ} (hu : 0 < u.im) : ModularUnlikelyIntersections.expTwoPiI u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, ModularUnlikelyIntersections.norm_expTwoPiI2]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem beta_re_eq {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).re := by
  simp [ModularUnlikelyIntersections.UpperHalfPlaneParametrization.β]

theorem beta_im_eq {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im := by
  simp [ModularUnlikelyIntersections.UpperHalfPlaneParametrization.β]

theorem norm_phi_le {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (ModularUnlikelyIntersections.expTwoPiI u)‖ ≤ |P.B| :=
  (P.bound k _ (exp_two_pi_i_mem_unit_ball hu)).trans (le_abs_self _)

theorem beta_re_bound_im_lower {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ ModularUnlikelyIntersections.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.hyPos ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := norm_phi_le P hpos k
  have hSingleLe : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [beta_re_eq]
    have h3 := Complex.abs_re_le_norm (P.φ k (ModularUnlikelyIntersections.expTwoPiI u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [beta_im_eq]
    have := P.hBoundSpec k _ (exp_two_pi_i_mem_unit_ball hpos)
    linarith

theorem mobius_relation_components {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : ModularUnlikelyIntersections.IsPosDetMobiusImage g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem int_cast_zero_or_one_le_abs (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem imaginary_part_mul_denom_sq (a b c d x1 hYPos7 coordX2 y2 : ℝ)
    (hReCases : a * x1 + b = coordX2 * (c * x1 + d) - y2 * (c * hYPos7))
    (haEq7 : a * hYPos7 = y2 * (c * x1 + d) + coordX2 * (c * hYPos7)) :
    y2 * ((c * x1 + d) ^ 2 + (c * hYPos7) ^ 2) = (a * d - b * c) * hYPos7 := by
  linear_combination (-(c * x1 + d)) * haEq7 + (c * hYPos7) * hReCases

theorem poly_aux_inequalities (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have hXLeSq : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA2LeA3 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hA3LeA4 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hOneLeA4 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have hA3XLe : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have hSqEq : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have hAAXLe : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have hA2X2Le : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have hXLe : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have hFourEq : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have hA3X2Le : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have hA2XLe : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have hAXLe : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem matrix_entries_bound (a b c d x1 hYPos7 coordX2 y2 K hyPos X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |coordX2| ≤ K) (hy0 : 0 < hyPos) (hy1 : hyPos ≤ hYPos7) (hy2 : hyPos ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : hyPos⁻¹ ≤ A)
    (hReCases : a * x1 + b = coordX2 * (c * x1 + d) - y2 * (c * hYPos7))
    (haEq7 : a * hYPos7 = y2 * (c * x1 + d) + coordX2 * (c * hYPos7)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, hScale, hConstraint, hSpec, hWeight, hPowLe⟩ := poly_aux_inequalities A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have hANonneg : 0 ≤ A := by linarith
  have hOneLeAy : 1 ≤ A * hyPos := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have hXNonneg : 0 ≤ X := by linarith
  have hAXNonneg : 0 ≤ A * X := mul_nonneg hANonneg hXNonneg
  have hYPos : 0 < hYPos7 := by linarith
  have hYTwoPos : 0 < y2 := by linarith
  have hScaleBound22 : ∀ t M : ℝ, 0 ≤ t → t * hyPos ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * hyPos) := mul_le_mul_of_nonneg_left hOneLeAy ht
      _ = A * (t * hyPos) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h hANonneg
  have key := imaginary_part_mul_denom_sq a b c d x1 hYPos7 coordX2 y2 hReCases haEq7
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have hADPos : 0 < a * d := by linarith
    have hAbsAGe : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at hADPos
      · exact h
    have hAbsDGe : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at hADPos
      · exact h
    have hAbsMulLe : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos hADPos]; linarith
    have haAbsLe : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) hAbsDGe).trans hAbsMulLe
    have hDAbsLe2 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) hAbsAGe).trans hAbsMulLe
    have hb : b = coordX2 * d - a * x1 := by linarith
    have hbAbsLe : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |coordX2 * d - a * x1| ≤ |coordX2 * d| + |a * x1| := abs_sub _ _
        _ = |coordX2| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) hDAbsLe2 (abs_nonneg _) hANonneg
            · exact mul_le_mul haAbsLe (hx1.trans hKA) (abs_nonneg _) hXNonneg
        _ = 2 * A * X := by ring
    have hAbsZeroLe : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, hAbsZeroLe, by linarith⟩
  ·
    have hOneLeCSq : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at hReCases haEq7 key
    generalize hDetEq13 : a * d - b * c = N at hN hNX key
    have hq : hYPos7 * (c ^ 2 * hYPos7 * y2) ≤ hYPos7 * N := by
      have : y2 * (c * hYPos7) ^ 2 ≤ y2 * (p ^ 2 + (c * hYPos7) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) hYTwoPos.le
      calc hYPos7 * (c ^ 2 * hYPos7 * y2) = y2 * (c * hYPos7) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * hYPos7) ^ 2) := this
        _ = hYPos7 * N := by rw [key]; ring
    have hCSqYLe : c ^ 2 * hYPos7 * y2 ≤ N := le_of_mul_le_mul_left hq hYPos
    have hCSqProdLeX : c ^ 2 * hYPos7 * y2 ≤ X := hCSqYLe.trans hNX
    have h1 : hYPos7 * hyPos ≤ X := by
      have : 1 * hYPos7 * hyPos ≤ c ^ 2 * hYPos7 * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hOneLeCSq hYPos.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * hyPos ≤ X := by
      have : 1 * hyPos * y2 ≤ c ^ 2 * hYPos7 * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hOneLeCSq hy1 hy0.le (by positivity)) hYTwoPos.le
      linarith
    have hYOneLeAX : hYPos7 ≤ A * X := hScaleBound22 hYPos7 X hYPos.le h1
    have hYTwoLeAX : y2 ≤ A * X := hScaleBound22 y2 X hYTwoPos.le h2
    have hAbsCYLe : |c| * hYPos7 ≤ A * X := by
      apply hScaleBound22 _ _ (by positivity)
      have h5 : |c| * hYPos7 * hyPos ≤ c ^ 2 * hYPos7 * hyPos :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hYPos.le) hy0.le
      have hCSqYMono : c ^ 2 * hYPos7 * hyPos ≤ c ^ 2 * hYPos7 * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have hAbsCLe : |c| ≤ A ^ 2 * X := by
      have hYSqLe : hyPos * hyPos ≤ hYPos7 * y2 := mul_le_mul hy1 hy2 hy0.le hYPos.le
      have h7 : c ^ 2 * hyPos ≤ A * X := by
        apply hScaleBound22 _ _ (by positivity)
        have : c ^ 2 * (hyPos * hyPos) ≤ c ^ 2 * (hYPos7 * y2) := mul_le_mul_of_nonneg_left hYSqLe (sq_nonneg c)
        calc c ^ 2 * hyPos * hyPos = c ^ 2 * (hyPos * hyPos) := by ring
          _ ≤ c ^ 2 * (hYPos7 * y2) := this
          _ = c ^ 2 * hYPos7 * y2 := by ring
          _ ≤ X := hCSqProdLeX
      have hCSqLe : c ^ 2 ≤ A * (A * X) := hScaleBound22 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := hCSqLe
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * hyPos ≤ A * X * X := by
      have hYTwoPLe : y2 * p ^ 2 ≤ N * hYPos7 := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hYTwoPos.le
      have hNYLe : N * hYPos7 ≤ X * (A * X) := mul_le_mul hNX hYOneLeAX hYPos.le hXNonneg
      have h12 : hyPos * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * hyPos = hyPos * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := hScaleBound22 _ _ (sq_nonneg p) hp2
      have hPSqLe : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq hPSqLe hAXNonneg
    have hDAbsLe2 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul hAbsCLe (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have haAbsLe : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hAbsAYLe : |a| * hYPos7 ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * hYPos7 = |y2 * p + coordX2 * (c * hYPos7)| := by
          rw [← haEq7, abs_mul, abs_of_pos hYPos]
        rw [this]
        calc |y2 * p + coordX2 * (c * hYPos7)| ≤ |y2 * p| + |coordX2 * (c * hYPos7)| := abs_add_le _ _
          _ = y2 * |p| + |coordX2| * (|c| * hYPos7) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hYTwoPos, abs_of_pos hYPos]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul hYTwoLeAX hpX (abs_nonneg _) hAXNonneg
              · exact mul_le_mul (hx2.trans hKA) hAbsCYLe (by positivity) hANonneg
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have hAbsAYZeroLe : |a| * hyPos ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have hAbsALe : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := hScaleBound22 _ _ (abs_nonneg a) hAbsAYZeroLe
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := hAbsALe
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have hbAbsLe : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = coordX2 * p - y2 * (c * hYPos7) - a * x1 := by linarith
      have hYTwoCYLe : y2 * (|c| * hYPos7) ≤ X := by
        have : y2 * (|c| * hYPos7) ≤ y2 * (c ^ 2 * hYPos7) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc hYPos.le) hYTwoPos.le
        calc y2 * (|c| * hYPos7) ≤ y2 * (c ^ 2 * hYPos7) := this
          _ = c ^ 2 * hYPos7 * y2 := by ring
          _ ≤ X := hCSqProdLeX
      rw [hb']
      calc |coordX2 * p - y2 * (c * hYPos7) - a * x1| ≤ |coordX2 * p - y2 * (c * hYPos7)| + |a * x1| := abs_sub _ _
        _ ≤ |coordX2 * p| + |y2 * (c * hYPos7)| + |a * x1| := by
            have := abs_sub (coordX2 * p) (y2 * (c * hYPos7)); linarith
        _ = |coordX2| * |p| + y2 * (|c| * hYPos7) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hYTwoPos, abs_of_pos hYPos]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ hYTwoCYLe)
            · exact mul_le_mul haAbsLe (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) hANonneg
        _ ≤ 4 * A ^ 4 * X ^ 2 := hScale
    exact ⟨by linarith, hbAbsLe, by linarith, by linarith⟩

end ModularUnlikelyIntersections.H.Diophantine2

namespace ModularUnlikelyIntersections.H

open ModularUnlikelyIntersections.H.Diophantine2 in
theorem matrix_entry_statement_holds : matrixEntryBound := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.hyPos⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel hik
  have hSpecI := beta_re_bound_im_lower P hu i
  have hSpecK := beta_re_bound_im_lower P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨hReCases, haEq7⟩ := mobius_relation_components hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans hSpecI.1
  have hy : 0 < P.hyPos := P.hBoundPos
  have hs := matrix_entries_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.hyPos X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.hyPos⁻¹)
    (int_cast_zero_or_one_le_abs _) (int_cast_zero_or_one_le_abs _) (int_cast_zero_or_one_le_abs _) hSpecI.1 hSpecK.1 hy
    (by linarith [hSpecI.2, he0 i]) (by linarith [hSpecK.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact hik) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) hReCases haEq7
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end ModularUnlikelyIntersections.H
