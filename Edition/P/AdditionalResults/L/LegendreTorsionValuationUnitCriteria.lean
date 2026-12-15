/- Reading edition
Combines valuation inequalities with the Legendre cubic, doubling and addition identities
to derive integrality and unit criteria for torsion coordinates and their differences.
-/

import Mathlib
import P.AdditionalResults.L.LegendreCurveIsogenyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C.Main6
open Polynomial WeierstrassCurve.Affine

section Val

variable {SampleDomain : Type} [Field SampleDomain] (O : ValuationSubring SampleDomain)

theorem natCast_le_one (n : ℕ) : O.valuation (n : SampleDomain) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem le_of_sq_le_sq_nonneg {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem lt_one_of_sq_lt_one {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem eq_one_of_two_of_sq_eq {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem valuation_mul_lt_one8 {a b : SampleDomain} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem valuation_mul_lt_one9 {a b : SampleDomain} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one8 O hb ha

theorem val_prod_le_add {a b : SampleDomain} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem twice_pow_le {a : SampleDomain} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem norm_sub_lt_of_lt {a b : SampleDomain} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem scheme_sub_le_sum_pair {a b : SampleDomain} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem val_add_le {a b : SampleDomain} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem right_eq_one_of_mul_eq_one {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem val_two_and_nat_eq_one {n : ℕ} (h : O.valuation (2 * (n : SampleDomain)) = 1) :
    O.valuation (2 : SampleDomain) = 1 ∧ O.valuation (n : SampleDomain) = 1 := by
  have h2 : O.valuation (2 : SampleDomain) ≤ 1 := by simpa using natCast_le_one O 2
  rw [map_mul] at h
  refine ⟨right_eq_one_of_mul_eq_one O (natCast_le_one O n) h2 ?_, right_eq_one_of_mul_eq_one O h2 (natCast_le_one O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {SampleDomain : Type} [Field SampleDomain]

theorem eval_legendre_cubic2 (l x : SampleDomain) : (f l).eval x = x ^ 3 + alpha_vanishes_on_grade_two l * x ^ 2 + l * x := by
  simp only [f, alpha_vanishes_on_grade_two, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring SampleDomain)

theorem val_quadratic_coeff_le_one {l : SampleDomain} (hl : O.valuation l = 1) : O.valuation (alpha_vanishes_on_grade_two l) ≤ 1 := by
  simp only [alpha_vanishes_on_grade_two]; rw [Valuation.map_neg]; exact val_add_le O (by simp) hl.le

theorem le_partition2 {l x : SampleDomain} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [eval_legendre_cubic2]
  exact val_add_le O (val_add_le O (twice_pow_le O hx 3) (val_prod_le_add O (val_quadratic_coeff_le_one O hl) (twice_pow_le O hx 2)))
    (val_prod_le_add O hl.le hx)

theorem prepend_digit_unit_invariant {l x : SampleDomain} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := le_partition2 O hl hx
  by_contra hNonzero
  have hlt := lt_of_le_of_ne hf hNonzero
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply lt_one_of_sq_lt_one O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : SampleDomain) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at hNonzero
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (scheme_sub_le_sum_pair O hx hl.le) (fun e => hNonzero (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact norm_sub_lt_of_lt O (valuation_mul_lt_one8 O hxl (val_add_le O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have hxLower : O.valuation (x - 1) < 1 := lt_of_le_of_ne (scheme_sub_le_sum_pair O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact norm_sub_lt_of_lt O hq (valuation_mul_lt_one8 O hxLower (val_add_le O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have hxZeroEq : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact norm_sub_lt_of_lt O (valuation_mul_lt_one8 O hxZeroEq hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem val_cubic_derivative_at_root {l x : SampleDomain} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * alpha_vanishes_on_grade_two l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : SampleDomain) ^ 2 + 2 * alpha_vanishes_on_grade_two l * 1 + l = 1 - l := by simp only [alpha_vanishes_on_grade_two]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * alpha_vanishes_on_grade_two l * l + l = -(l * (1 - l)) := by simp only [alpha_vanishes_on_grade_two]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section AlgebraicCurveData

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

omit [CharZero SampleDomain] [DecidableEq SampleDomain] in
theorem point_y_sq_eq_eval_cubic (l : SampleDomain) (T : (CellSide l).toAffine.Point) (hT : T ≠ 0) :
    V.hInvLogMulLe T ^ 2 = (f l).eval (xc T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.hInvLogMulLe, xc, eval_legendre_cubic2]
    simp only [CellSide] at he
    linear_combination he

theorem point_y_eq_zero_of_two_smul_eq_zero {l : SampleDomain} (T : (CellSide l).toAffine.Point) (h2 : 2 • T = 0) : V.hInvLogMulLe T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.hInvLogMulLe]
    have hy' : y = -y := by simpa [negY, CellSide] using hy
    have hTwo2 : (2 : SampleDomain) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp hTwo2).resolve_left two_ne_zero

omit [CharZero SampleDomain] [DecidableEq SampleDomain] in
theorem eq_or_eq_neg_of_x_eq2 {l : SampleDomain} (S T : (CellSide l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : xc S = xc T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [xc] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end AlgebraicCurveData

theorem coordinates_integral_of_x_bound (h3 : torsionXValuationBound) : torsionCoordinatesIntegral := by
  intro SampleDomain _ _ _ O l n hn h2n hl h1l T hnScale hT
  have hLowerBound : l ≠ 0 := by rintro rfl; simp at hl
  have hLamBound2 : l ≠ 1 := by rintro rfl; simp at h1l
  have hvSpec := (val_two_and_nat_eq_one O h2n).2
  have hx := h3 SampleDomain O.ValueGroup O.valuation l hLowerBound hLamBound2 T n hn hnScale hT
  rw [hvSpec, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, le_of_sq_le_sq_nonneg O ?_⟩
  rw [← map_pow, point_y_sq_eq_eval_cubic l T hT]
  exact le_partition2 O hl hx

theorem y_unit_of_x_bound_and_doubling (h3 : torsionXValuationBound) (hd : legendreDoublingFormula) : torsionYUnitAwayFromTwoTorsion := by
  intro SampleDomain _ _ _ O l n hn h2n hl h1l T hnScale hT hTwoDivT
  have hLowerBound : l ≠ 0 := by rintro rfl; simp at hl
  have hLamBound2 : l ≠ 1 := by rintro rfl; simp at h1l
  have hVSpec3 := (val_two_and_nat_eq_one O h2n).1
  have hint := coordinates_integral_of_x_bound h3 SampleDomain O l n hn h2n hl h1l
  have hxScale := (hint T hnScale hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, hnScale, smul_zero]) hTwoDivT).1
  obtain ⟨hfNeZero2, hx2⟩ := hd SampleDomain l hLowerBound hLamBound2 T hT hTwoDivT
  have hFourEvalNe : (4 : SampleDomain) * (f l).eval (xc T) ≠ 0 := mul_ne_zero (by norm_num) hfNeZero2
  have h4 : O.valuation (4 : SampleDomain) = 1 := by
    have e : (4 : SampleDomain) = 2 * 2 := by norm_num
    rw [e, map_mul, hVSpec3, one_mul]
  have key : O.valuation ((xc T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (xc T)) := by
    have e : (xc T ^ 2 - l) ^ 2 = xc (2 • T) * (4 * (f l).eval (xc T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ hFourEvalNe).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := prepend_digit_unit_invariant O hl h1l hxScale key
  rw [← point_y_sq_eq_eval_cubic l T hT, map_pow] at hfu
  exact eq_one_of_two_of_sq_eq O hfu (hint T hnScale hT).2

theorem x_sub_unit_of_bound_and_identities (h3 : torsionXValuationBound) (hd : legendreDoublingFormula) (hs : legendreAddSubIdentities) : torsionXDifferenceUnit := by
  intro SampleDomain _ _ _ O l n hn h2n hl h1l S T hnS hnScale hS hT hST hNeNeg2
  have hLowerBound : l ≠ 0 := by rintro rfl; simp at hl
  have hLamBound2 : l ≠ 1 := by rintro rfl; simp at h1l
  have hVSpec3 := (val_two_and_nat_eq_one O h2n).1
  have hint := coordinates_integral_of_x_bound h3 SampleDomain O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have hxScale := (hint T hnScale hT).1
  have hp : S + T ≠ 0 := fun h => hNeNeg2 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, hnScale, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, hnScale, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs SampleDomain l hLowerBound hLamBound2 S T hS hT hST hNeNeg2
  have hNormIdentity : (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
      4 * (f l).eval (xc T) + (xc S - xc T) *
        (2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) + 2 * xc T * (xc S - xc T)) := by
    rw [hsum, eval_legendre_cubic2]; ring
  have hsle : O.valuation (xc S - xc T) ≤ 1 := scheme_sub_le_sum_pair O hxS hxScale
  have hpPow : O.valuation (xc (S + T) + xc (S - T)) ≤ 1 := val_add_le O hxp hxm
  have h1 : O.valuation (1 : SampleDomain) ≤ 1 := by simp
  have hValDeriv : O.valuation (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) ≤ 1 :=
    val_add_le O (val_add_le O (val_prod_le_add O (by simpa using natCast_le_one O 3) (twice_pow_le O hxScale 2))
      (val_prod_le_add O (val_prod_le_add O hVSpec3.le (val_quadratic_coeff_le_one O hl)) hxScale)) hl.le
  have hPointwiseLe : O.valuation (2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) + 2 * xc T * (xc S - xc T)) ≤ 1 :=
    val_add_le O (val_prod_le_add O hVSpec3.le hValDeriv) (val_prod_le_add O (val_prod_le_add O hVSpec3.le hxScale) hsle)
  by_contra hNonzero
  have hslt : O.valuation (xc S - xc T) < 1 := lt_of_le_of_ne hsle hNonzero
  by_cases hTwoDivT : 2 • T = 0
  · have hfNeZero2 : (f l).eval (xc T) = 0 := by
      rw [← point_y_sq_eq_eval_cubic l T hT, point_y_eq_zero_of_two_smul_eq_zero T hTwoDivT]; ring
    have hs0 : xc S - xc T ≠ 0 := fun h => by
      rcases eq_or_eq_neg_of_x_eq2 S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, hNeNeg2 h]
    have e2 : (xc (S + T) + xc (S - T)) * (xc S - xc T) =
        2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) + 2 * xc T * (xc S - xc T) := by
      have := hNormIdentity
      rw [hfNeZero2, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have e3 : 2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) =
        (xc (S + T) + xc (S - T)) * (xc S - xc T) - 2 * xc T * (xc S - xc T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l)) < 1 := by
      rw [e3]
      exact norm_sub_lt_of_lt O (valuation_mul_lt_one9 O hpPow hslt) (valuation_mul_lt_one9 O (val_prod_le_add O hVSpec3.le hxScale) hslt)
    rw [map_mul, hVSpec3, one_mul, val_cubic_derivative_at_root O hl h1l hfNeZero2] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (xc T)) = 1 := by
      rw [← point_y_sq_eq_eval_cubic l T hT, map_pow, y_unit_of_x_bound_and_doubling h3 hd SampleDomain O l n hn h2n hl h1l T hnScale hT hTwoDivT, one_pow]
    have h4 : O.valuation (4 : SampleDomain) = 1 := by
      have e : (4 : SampleDomain) = 2 * 2 := by norm_num
      rw [e, map_mul, hVSpec3, one_mul]
    have hEstimate12 : 4 * (f l).eval (xc T) = (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 -
        (xc S - xc T) *
          (2 * (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T + l) + 2 * xc T * (xc S - xc T)) := by
      rw [hNormIdentity]; ring
    have hlt : O.valuation (4 * (f l).eval (xc T)) < 1 := by
      rw [hEstimate12]
      refine norm_sub_lt_of_lt O (valuation_mul_lt_one9 O hpPow ?_) (valuation_mul_lt_one8 O hslt hPointwiseLe)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end CyclicIsogenyBounds.C.Main6
