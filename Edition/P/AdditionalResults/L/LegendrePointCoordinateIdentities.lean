/- Reading edition
Derives addition, subtraction, doubling and two-torsion translation formulas for Legendre
x-coordinates and factors the quadratic with reciprocal sum and difference coordinates as
roots.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.LegendreCoordinates

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem exists_polynomial_simple_root (l : SampleDomain) {x y : SampleDomain} (h : (CellSide l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + alpha_vanishes_on_grade_two l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [CellSide] at e
  linear_combination e

theorem legendre_negY (l x y : SampleDomain) : (CellSide l).toAffine.negY x y = -y := by
  simp [negY, CellSide]

theorem eval_legendre_cubic (l x : SampleDomain) : (f l).eval x = x ^ 3 + alpha_vanishes_on_grade_two l * x ^ 2 + l * x := by
  simp [f, alpha_vanishes_on_grade_two]
  ring

theorem point_x_neg2 (l : SampleDomain) (T : (CellSide l).toAffine.Point) : xc (-T) = xc T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem point_x_zero (l : SampleDomain) : xc (0 : (CellSide l).toAffine.Point) = 0 := rfl

theorem pair2 (l activeSlot frameCoordinate coord9 scaledProfile : SampleDomain) (hS : (CellSide l).toAffine.Nonsingular activeSlot frameCoordinate)
    (hT : (CellSide l).toAffine.Nonsingular coord9 scaledProfile) (hx : activeSlot ≠ coord9) :
    xc (Point.some activeSlot frameCoordinate hS + Point.some coord9 scaledProfile hT) * (activeSlot - coord9) ^ 2 =
      (frameCoordinate - scaledProfile) ^ 2 - (alpha_vanishes_on_grade_two l + activeSlot + coord9) * (activeSlot - coord9) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : activeSlot - coord9 ≠ 0 := sub_ne_zero.mpr hx
  simp only [xc, addX, slope_of_X_ne hx]
  simp only [CellSide]
  field_simp
  ring

theorem normalize_to_quadric (c u v : SampleDomain) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end CyclicIsogenyBounds.C.LegendreCoordinates

namespace CyclicIsogenyBounds.C.LegendreCoordinates

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem tower_sub_eq_shiftOverlap (l activeSlot frameCoordinate coord9 scaledProfile : SampleDomain) (hS : (CellSide l).toAffine.Nonsingular activeSlot frameCoordinate)
    (hT : (CellSide l).toAffine.Nonsingular coord9 scaledProfile) (hx : activeSlot ≠ coord9) :
    xc (Point.some activeSlot frameCoordinate hS - Point.some coord9 scaledProfile hT) * (activeSlot - coord9) ^ 2 =
      (frameCoordinate + scaledProfile) ^ 2 - (alpha_vanishes_on_grade_two l + activeSlot + coord9) * (activeSlot - coord9) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, pair2 l activeSlot frameCoordinate coord9 _ hS _ hx, legendre_negY]
  ring

theorem point_x_ne_of_ne_pm (l : SampleDomain) (S T : (CellSide l).toAffine.Point) (hS0 : S ≠ 0) (hT0 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : xc S ≠ xc T := by
  rcases S with _ | ⟨activeSlot, frameCoordinate, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨coord9, scaledProfile, hT⟩
  · exact absurd rfl hT0
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem add_sub_identity (l : SampleDomain) (S T : (CellSide l).toAffine.Point) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hx : xc S ≠ xc T) :
    xc (S + T) * xc (S - T) * (xc S - xc T) ^ 2 = (xc S * xc T - l) ^ 2 ∧
      (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
        2 * (xc S + xc T) * (xc S * xc T + l) + 4 * alpha_vanishes_on_grade_two l * xc S * xc T := by
  rcases S with _ | ⟨activeSlot, frameCoordinate, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨coord9, scaledProfile, hT⟩
  · exact absurd rfl hT0
  have hx' : activeSlot ≠ coord9 := hx
  have hP := pair2 l activeSlot frameCoordinate coord9 scaledProfile hS hT hx'
  have hM := tower_sub_eq_shiftOverlap l activeSlot frameCoordinate coord9 scaledProfile hS hT hx'
  have hSEq := exists_polynomial_simple_root l hS
  have eT := exists_polynomial_simple_root l hT
  have hDiffSqNe : (activeSlot - coord9) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (activeSlot - coord9) ^ 2 = (activeSlot * coord9 - l) ^ 2 ∧ (_ + _) * (activeSlot - coord9) ^ 2 =
    2 * (activeSlot + coord9) * (activeSlot * coord9 + l) + 4 * alpha_vanishes_on_grade_two l * activeSlot * coord9
  constructor
  · apply mul_right_cancel₀ hDiffSqNe
    linear_combination (xc (Point.some activeSlot frameCoordinate hS - Point.some coord9 scaledProfile hT) * (activeSlot - coord9) ^ 2) * hP +
      ((frameCoordinate - scaledProfile) ^ 2 - (alpha_vanishes_on_grade_two l + activeSlot + coord9) * (activeSlot - coord9) ^ 2) * hM +
      ((frameCoordinate ^ 2 - scaledProfile ^ 2 + (activeSlot ^ 3 + alpha_vanishes_on_grade_two l * activeSlot ^ 2 + l * activeSlot) - (coord9 ^ 3 + alpha_vanishes_on_grade_two l * coord9 ^ 2 + l * coord9)) -
        2 * (alpha_vanishes_on_grade_two l + activeSlot + coord9) * (activeSlot - coord9) ^ 2) * hSEq +
      (-(frameCoordinate ^ 2 - scaledProfile ^ 2 + (activeSlot ^ 3 + alpha_vanishes_on_grade_two l * activeSlot ^ 2 + l * activeSlot) - (coord9 ^ 3 + alpha_vanishes_on_grade_two l * coord9 ^ 2 + l * coord9)) -
        2 * (alpha_vanishes_on_grade_two l + activeSlot + coord9) * (activeSlot - coord9) ^ 2) * eT
  · linear_combination hP + hM + 2 * hSEq + 2 * eT

theorem point_x_add_self_formula (l : SampleDomain) (T : (CellSide l).toAffine.Point) (hT0 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (xc T) ≠ 0 ∧ 4 * (f l).eval (xc T) ≠ 0 ∧
      xc (T + T) = (xc T ^ 2 - l) ^ 2 / (4 * (f l).eval (xc T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0
  have hy : y ≠ (CellSide l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := legendre_negY l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := exists_polynomial_simple_root l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [eval_legendre_cubic]; linear_combination (-4) * e
  have hFourEvalNe : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => hFourEvalNe (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), hFourEvalNe, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (CellSide l).toAffine.slope x x y y with hLDef
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * alpha_vanishes_on_grade_two l * x + l := by
    rw [hLDef, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [CellSide]
  rw [eq_div_iff hFourEvalNe, eval_legendre_cubic]
  simp only [addX, CellSide]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * alpha_vanishes_on_grade_two l * x + l)) * hL - 4 * L ^ 2 * e

theorem point_x_add_zero_x_point (l : SampleDomain) (hl : l ≠ 0) (T : (CellSide l).toAffine.Point) (hT0 : T ≠ 0)
    (hETBound : T ≠ falseTaggedIndex l hl) : xc (T + falseTaggedIndex l hl) = l / xc T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0
  have e := exists_polynomial_simple_root l h
  have hx : x ≠ 0 := by
    intro hx0
    apply hETBound
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [falseTaggedIndex, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show xc (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (CellSide l).toAffine.slope x 0 y 0 with hLDef
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [hLDef, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, CellSide]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem diagonal_sum_eq_four_mul_cubic (l x : SampleDomain) :
    2 * (x + x) * (x * x + l) + 4 * alpha_vanishes_on_grade_two l * x * x = 4 * (f l).eval x := by
  rw [eval_legendre_cubic]; ring

theorem quadratic_factor_of_sum_prod (c b s2 u v : SampleDomain) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [normalize_to_quadric, h1, h2]

theorem reciprocal_double_identity [CharZero SampleDomain] (l : SampleDomain) (T : (CellSide l).toAffine.Point) (hT0 : T ≠ 0)
    (hc : xc T * xc T ≠ l) :
    (T + T ≠ 0 → xc (T + T) ≠ 0) ∧
      (xc T * xc T - l) ^ 2 * (xc (T + T))⁻¹ = 4 * (f l).eval (xc T) := by
  have hSqDiffNe : (xc T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, point_x_zero, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl hT0
    have hy : y = (CellSide l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [legendre_negY] at hy
    have hy0 : y = 0 := by
      have : (2 : SampleDomain) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := exists_polynomial_simple_root l h
    show 0 = 4 * (f l).eval x
    rw [eval_legendre_cubic]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, hFourEvalNe, hx2⟩ := point_x_add_self_formula l T hT0 h2
    have hNonzero : xc (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero hSqDiffNe hFourEvalNe
    refine ⟨fun _ => hNonzero, ?_⟩
    rw [hx2, inv_div, show (xc T * xc T - l) ^ 2 = (xc T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ hSqDiffNe]

end

end CyclicIsogenyBounds.C.LegendreCoordinates

namespace CyclicIsogenyBounds.C

open Polynomial WeierstrassCurve.Affine

theorem legendre_add_sub_identities : legendreAddSubIdentities := by
  intro SampleDomain _ _ _ l _ _ S T hS0 hT0 h1 h2
  exact LegendreCoordinates.add_sub_identity l S T hS0 hT0 (LegendreCoordinates.point_x_ne_of_ne_pm l S T hS0 hT0 h1 h2)

theorem modular_result : DuplicationIdentity := by
  intro SampleDomain _ l activeSlot coord9
  simp [f, alpha_vanishes_on_grade_two]
  ring

theorem legendre_doubling_formula : legendreDoublingFormula := by
  intro SampleDomain _ _ _ l _ _ T hT0 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := LegendreCoordinates.point_x_add_self_formula l T hT0 h2
  exact ⟨hf, hx⟩

theorem legendre_two_torsion_translation : legendreTwoTorsionTranslation := by
  intro SampleDomain _ _ _ l hl _ T hT0 hETBound
  exact LegendreCoordinates.point_x_add_zero_x_point l hl T hT0 hETBound

theorem reciprocal_add_sub_factorization : reciprocalAddSubFactorization := by
  intro SampleDomain _ _ _ l _ _ S T hS0 hT0 hc
  by_cases hx : xc S = xc T
  · rcases S with _ | ⟨activeSlot, frameCoordinate, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨coord9, scaledProfile, hT⟩
    · exact absurd rfl hT0
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨hNonzero, hmul⟩ := LegendreCoordinates.reciprocal_double_identity l _ hT0 hc
      rw [sub_self, LegendreCoordinates.point_x_zero, inv_zero]
      refine ⟨hNonzero, fun h' => absurd rfl h', LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, LegendreCoordinates.diagonal_sum_eq_four_mul_cubic]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [LegendreCoordinates.point_x_neg2] at hc
      obtain ⟨hNonzero, hmul⟩ := LegendreCoordinates.reciprocal_double_identity l _ hT0 hc
      rw [neg_add_cancel, show -Point.some coord9 scaledProfile hT - Point.some coord9 scaledProfile hT =
        -(Point.some coord9 scaledProfile hT + Point.some coord9 scaledProfile hT) by abel]
      simp only [LegendreCoordinates.point_x_neg2, LegendreCoordinates.point_x_zero, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => hNonzero (fun h2 => h' (by rw [h2, neg_zero])),
        LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, LegendreCoordinates.diagonal_sum_eq_four_mul_cubic]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := LegendreCoordinates.add_sub_identity l S T hS0 hT0 hx
    have hc0 : (xc S * xc T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (xc S - xc T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : xc (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : xc (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end CyclicIsogenyBounds.C
