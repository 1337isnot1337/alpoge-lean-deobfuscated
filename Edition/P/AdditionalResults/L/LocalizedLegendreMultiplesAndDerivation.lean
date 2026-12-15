/- Reading edition
Uses torsion unit estimates to justify recursive Legendre addition in a localization and
constructs a derivation whose evaluated torsion relation derivative is −2Ny.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.L.LegendreAdditionDerivationIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_ringInverse_of_isUnit2 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem point_congr {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem point_some_congr_x {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem valuation_factors_eq_one_of_mul {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section ModularRelations

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

def evalToField : LevelVector O x1 theta_mem_projective_cone hx hy →+* L := (algebraMap O L).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)

theorem localEval_algebraMap (p : MvPolynomial (Fin 2) O) :
    ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap _ (LevelVector O x1 theta_mem_projective_cone hx hy) p) = isScalar_eval O x1 theta_mem_projective_cone hx hy p := by
  unfold ground_dominates_ack_iterates; exact IsLocalization.lift_eq _ _

theorem evalToField_xA : evalToField O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) = x1 := by
  simp [evalToField, xA2, localEval_algebraMap, isScalar_eval]

theorem evalToField_yA : evalToField O x1 theta_mem_projective_cone hx hy (Y_eq_A O x1 theta_mem_projective_cone hx hy) = theta_mem_projective_cone := by
  simp [evalToField, Y_eq_A, localEval_algebraMap, isScalar_eval]

theorem isUnit_of_localEval_isUnit (a : LevelVector O x1 theta_mem_projective_cone hx hy) (h : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (hAbsBound4 O x1 theta_mem_projective_cone hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (LevelVector O x1 theta_mem_projective_cone hx hy) p s
  have hs : IsUnit (isScalar_eval O x1 theta_mem_projective_cone hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (isScalar_eval O x1 theta_mem_projective_cone hx hy p) := by
    have := congrArg (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy) hspec
    rw [map_mul, localEval_algebraMap, localEval_algebraMap] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (hAbsBound4 O x1 theta_mem_projective_cone hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (LevelVector O x1 theta_mem_projective_cone hx hy) (hAbsBound4 O x1 theta_mem_projective_cone hx hy) p s).2 hpc

theorem isUnit_of_evalToField_valuation_one (a : LevelVector O x1 theta_mem_projective_cone hx hy) (h : O.valuation (evalToField O x1 theta_mem_projective_cone hx hy a) = 1) : IsUnit a :=
  isUnit_of_localEval_isUnit O x1 theta_mem_projective_cone hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem local_legendre_equation (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    Y_eq_A O x1 theta_mem_projective_cone hx hy ^ 2 = xA2 O x1 theta_mem_projective_cone hx hy ^ 3 - (1 + lA2 O x1 theta_mem_projective_cone hx hy) * xA2 O x1 theta_mem_projective_cone hx hy ^ 2 +
      lA2 O x1 theta_mem_projective_cone hx hy * xA2 O x1 theta_mem_projective_cone hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold lA2
  linear_combination (-(Y_eq_A O x1 theta_mem_projective_cone hx hy ^ 2)) * h

theorem legendreDerivativeAt_eq (u : LevelVector O x1 theta_mem_projective_cone hx hy) :
    legendreDerivativeAt O x1 theta_mem_projective_cone hx hy u = 3 * u ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * u + lA2 O x1 theta_mem_projective_cone hx hy := by
  simp [legendreDerivativeAt, isFormula_satisfaction]; ring

theorem nonsingular_of_local_units {E : Type} [Field E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (l' : E)
    (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hTwo2 : IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    (CellSide l').toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (Y_eq_A O x1 theta_mem_projective_cone hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [CellSide, alpha_vanishes_on_grade_two]
    linear_combination this
  · have := (hTwo2.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [CellSide] using this

theorem map_multipleCoords_eq_nsmul {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (l' : E)
    (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hTwo2 : IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy))
    (h1 : (CellSide l').toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (Y_eq_A O x1 theta_mem_projective_cone hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - xA2 O x1 theta_mem_projective_cone hx hy)) →
      ∃ hi : (CellSide l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (Y_eq_A O x1 theta_mem_projective_cone hx hy) ≠ (CellSide l').toAffine.negY (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (Y_eq_A O x1 theta_mem_projective_cone hx hy)) := by
    have h0 := (hTwo2.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, CellSide]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (CellSide l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1) (α (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have exists_automorphy_factor := slope_of_Y_ne (W := (CellSide l').toAffine) rfl hay
    apply point_some_congr_x
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor, legendreDerivativeAt_eq]
      simp only [addX, negY, legendreWeierstrassCurve, CellSide, alpha_vanishes_on_grade_two, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, map_ringInverse_of_isUnit2 α _ hTwo2, hl]
      ring
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (Y_eq_A O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor, legendreDerivativeAt_eq]
      simp only [addY, negAddY, addX, negY, legendreWeierstrassCurve, CellSide, alpha_vanishes_on_grade_two, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, map_ringInverse_of_isUnit2 α _ hTwo2, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (CellSide l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1)
        (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have hNonzero : α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ≠ α (xA2 O x1 theta_mem_projective_cone hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne hNonzero]
    have exists_automorphy_factor := slope_of_X_ne (W := (CellSide l').toAffine) (y₁ := α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2)
      (y₂ := α (Y_eq_A O x1 theta_mem_projective_cone hx hy)) hNonzero
    apply point_some_congr_x
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor]
      simp only [addX, legendreWeierstrassCurve, CellSide, alpha_vanishes_on_grade_two, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, map_ringInverse_of_isUnit2 α _ hu2, hl]
      ring
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor]
      simp only [addY, negAddY, addX, negY, legendreWeierstrassCurve, CellSide, alpha_vanishes_on_grade_two, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, map_ringInverse_of_isUnit2 α _ hu2, hl]
      ring

end ModularRelations

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem valuation_nat_cast_le_one5 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem valuation_two_eq_one2 (O : ValuationSubring L) (N : ℕ) (hTwoUnit : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  valuation_factors_eq_one_of_mul O 2 N (by exact_mod_cast valuation_nat_cast_le_one5 O 2) (valuation_nat_cast_le_one5 O N) hTwoUnit

theorem neg_point_of_y_zero {l a : L} (h : (CellSide l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact point_congr rfl (by simp [negY, CellSide])

variable [DecidableEq L]

theorem even_smul_point_of_y_zero {l a : L} (h : (CellSide l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← neg_point_of_y_zero h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem torsion_coords_mem_valuationSubring (hint : CyclicIsogenyBounds.C.torsionCoordinatesIntegral) (relativeMass x1 theta_mem_projective_cone : L) (h : (CellSide relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (hValEq : addOrderOf (Point.some x1 theta_mem_projective_cone h) = N)
    (hU : HasGoodValuation O relativeMass N) : x1 ∈ O ∧ theta_mem_projective_cone ∈ O := by
  obtain ⟨hTwoUnit, -, hEvalEq, hRest5⟩ := hU
  have hNormAux : N • Point.some x1 theta_mem_projective_cone h = 0 := hValEq ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 theta_mem_projective_cone h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O relativeMass N (by omega) hTwoUnit hEvalEq hRest5 _ hNormAux hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff theta_mem_projective_cone).1 h2⟩

theorem local_torsion_units_and_eval (hY2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) (relativeMass x1 theta_mem_projective_cone : L)
    (h : (CellSide relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (hValEq : addOrderOf (Point.some x1 theta_mem_projective_cone h) = N) (hU : HasGoodValuation O relativeMass N) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation theta_mem_projective_cone = 1 ∧
      IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy) ∧ IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) ∧
      evalToField O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) = relativeMass ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy i).1 - xA2 O x1 theta_mem_projective_cone hx hy) := by
  obtain ⟨P, hPEq⟩ : ∃ P, P = Point.some x1 theta_mem_projective_cone h := ⟨_, rfl⟩
  rw [← hPEq] at hValEq
  obtain ⟨hTwoUnit, -, hEvalEq, hRest5⟩ := hU
  have hLowerBound : relativeMass ≠ 0 := by rintro rfl; simp at hEvalEq
  have hLamBound2 : relativeMass ≠ 1 := by rintro rfl; simp at hRest5
  have hNPos : 0 < N := by omega
  have hNormAux : N • P = 0 := hValEq ▸ addOrderOf_nsmul_eq_zero _
  have hOff2 : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (hValEq ▸ hi)
  have hP0 : P ≠ 0 := by simpa using hOff2 1 one_pos (by omega)
  obtain ⟨hVSpec3, -⟩ := valuation_two_eq_one2 O N hTwoUnit
  have hyv : O.valuation theta_mem_projective_cone = 1 := by
    have := hY2 L O relativeMass N hNPos hTwoUnit hEvalEq hRest5 P hNormAux hP0 (hOff2 2 (by norm_num) (by omega))
    rw [hPEq] at this; exact this
  have hTwoTwoUnit : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, hVSpec3, hTwoUnit, one_mul]
  have hDeriv7 : ∀ (a : L) (ha : (CellSide relativeMass).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := even_smul_point_of_y_zero ha N
    have hQLower : 2 • Point.some a 0 ha = 0 := by simpa using even_smul_point_of_y_zero ha 1
    have hNonzero : P ≠ Point.some a 0 ha := fun he => hOff2 2 (by norm_num) (by omega) (by rw [he]; exact hQLower)
    have hne' : P ≠ -Point.some a 0 ha := by rw [neg_point_of_y_zero]; exact hNonzero
    have hQNonneg : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have hTorsion5 : (2 * N) • P = 0 := by rw [mul_nsmul', hNormAux, smul_zero]
    have := hdiff L O relativeMass (2 * N) (by omega) hTwoTwoUnit hEvalEq hRest5 _ _ hTorsion5 hQ hP0 hQNonneg hNonzero hne'
    rw [hPEq] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using hDeriv7 0 (legendre_nonsingular_origin hLowerBound)
  have he1 : (CellSide relativeMass).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [CellSide, alpha_vanishes_on_grade_two]; ring, Or.inl ?_⟩
    simp only [CellSide, alpha_vanishes_on_grade_two]
    intro hc; apply hLamBound2; linear_combination hc
  have hSubOneUnit : O.valuation (x1 - 1) = 1 := hDeriv7 1 he1
  have hTwo2 : IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy) := isUnit_of_evalToField_valuation_one O x1 theta_mem_projective_cone hx hy _
    (by rw [map_mul, map_ofNat, evalToField_yA, map_mul, hVSpec3, hyv, one_mul])
  have hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) := isUnit_of_evalToField_valuation_one O x1 theta_mem_projective_cone hx hy _
    (by rw [map_mul, map_sub, map_one, evalToField_xA, map_mul, hvx, hSubOneUnit, one_mul])
  have hl : evalToField O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) = relativeMass := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hXTen : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hSubOneUnit; exact zero_ne_one hSubOneUnit
    have he : theta_mem_projective_cone ^ 2 = x1 ^ 3 - (1 + relativeMass) * x1 ^ 2 + relativeMass * x1 := by
      have := (equation_iff x1 theta_mem_projective_cone).1 h.1
      simp only [CellSide, alpha_vanishes_on_grade_two] at this; linear_combination this
    unfold lA2
    rw [map_sub, map_mul, map_pow, map_ringInverse_of_isUnit2 _ _ hw, map_mul, map_sub, map_one, evalToField_xA, evalToField_yA, he]
    field_simp
    ring
  have hFirst := nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy (evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwo2 hw
  have hP4 : Point.some _ _ hFirst = P := by rw [hPEq]; exact point_congr (evalToField_xA ..) (evalToField_yA ..)
  refine ⟨hvx, hSubOneUnit, hyv, hTwo2, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hDivUpper upperScaleNN
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy (evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwo2 hFirst j
      (fun j' hj' hjPrimeNeJ => IH j' (by omega) hj' (by omega))
    rw [hP4] at hPi
    have hS : xc ((j + 2) • P) = evalToField O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have hNLe2 : N • ((j + 2) • P) = 0 := by rw [smul_comm, hNormAux, smul_zero]
    have hS0 := hOff2 (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => hOff2 (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have hNeNeg3 : (j + 2) • P ≠ -P := fun he => hOff2 (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have hWitness := hdiff L O relativeMass N hNPos hTwoUnit hEvalEq hRest5 _ _ hNLe2 hNormAux hS0 hP0 hST hNeNeg3
    rw [hS, hPEq] at hWitness
    apply isUnit_of_evalToField_valuation_one
    rw [map_sub, evalToField_xA]; exact hWitness

end Main

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L

open WeierstrassCurve.Affine

theorem local_torsion_coords_of_estimates (hint : CyclicIsogenyBounds.C.torsionCoordinatesIntegral) (hY2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) : CyclicIsogenyBounds.L.LocalTorsionCoordinates := by
  intro L _ _ _ relativeMass x1 theta_mem_projective_cone h N O hN hValEq hU
  obtain ⟨hx, hy⟩ := LocalLegendreArithmetic.torsion_coords_mem_valuationSubring hint relativeMass x1 theta_mem_projective_cone h N O hN hValEq hU
  obtain ⟨hvx, hSubOneUnit, -, hTwo2, hw, hl, hu⟩ := LocalLegendreArithmetic.local_torsion_units_and_eval hY2 hdiff relativeMass x1 theta_mem_projective_cone h N O hN hValEq hU hx hy
  refine ⟨hx, hy, hvx, hSubOneUnit, hTwo2, hu, hw, hl, ?_⟩
  intro E _ _ α i hiBound3 upperScaleNN
  have h1 := LocalLegendreArithmetic.nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy α _ rfl hTwo2 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact LocalLegendreArithmetic.map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy α _ rfl hTwo2 h1 j (fun j' hj' hjPrimeNeJ => hu j' hj' (by omega))

end CyclicIsogenyBounds.L

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem exists_derivation_apply_eq_one2 (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    ∃ d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) d ∧
      d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * Y_eq_A O x1 theta_mem_projective_cone hx hy ∧
      d (Y_eq_A O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let D_one_pos : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization ℤ (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)
    (hAbsBound4 O x1 theta_mem_projective_cone hx hy).primeCompl (D_one_pos.restrictScalars ℤ)
  have hR : ∀ p, (D_one_pos.restrictScalars ℤ) p = D_one_pos p := fun _ => rfl
  have hXZero : algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 0) = xA2 O x1 theta_mem_projective_cone hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 1) = Y_eq_A O x1 theta_mem_projective_cone hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (hAbsBound4 O x1 theta_mem_projective_cone hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← hXZero, hD', hR]
    simp only [D_one_pos, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, hXZero, hX1, smul_eq_mul]
    linear_combination (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [D_one_pos, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, hXZero, hX1, smul_eq_mul]
    rw [legendreDerivativeAt_eq]
    unfold lA2
    linear_combination (xA2 O x1 theta_mem_projective_cone hx hy ^ 2 - xA2 O x1 theta_mem_projective_cone hx hy) * h

theorem derivation_lA_eq_zero (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (hdx : d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)
    (hdy : d (Y_eq_A O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy)) :
    d (lA2 O x1 theta_mem_projective_cone hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have hdAux : d (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) =
      (2 * xA2 O x1 theta_mem_projective_cone hx hy - 1) * (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := deriv_inverse_of_mul_eq_one d _ _ h
  rw [hdAux] at hdu
  rw [legendreDerivativeAt_eq] at hdy
  unfold lA2 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * Y_eq_A O x1 theta_mem_projective_cone hx hy) * h

theorem multipleCoords_deriv_and_equation (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hTwo2 : IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (hdx : d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)
    (hdy : d (Y_eq_A O x1 theta_mem_projective_cone hx hy) = 3 * xA2 O x1 theta_mem_projective_cone hx hy ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * xA2 O x1 theta_mem_projective_cone hx hy +
      lA2 O x1 theta_mem_projective_cone hx hy)
    (hdl : d (lA2 O x1 theta_mem_projective_cone hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - xA2 O x1 theta_mem_projective_cone hx hy)) →
      d (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 ∧
      d (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 = ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) *
        (3 * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 +
          lA2 O x1 theta_mem_projective_cone hx hy) ∧
      (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 ^ 2 = (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 3 -
        (1 + lA2 O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 2 +
          lA2 O x1 theta_mem_projective_cone hx hy * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 =
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) ^ 2 +
          (1 + lA2 O x1 theta_mem_projective_cone hx hy) - xA2 O x1 theta_mem_projective_cone hx hy - xA2 O x1 theta_mem_projective_cone hx hy := by
      show (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) = _
      simp only [addX, legendreWeierstrassCurve]; ring
    have hy2 : (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 =
        -((legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) *
          ((multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 - xA2 O x1 theta_mem_projective_cone hx hy) + Y_eq_A O x1 theta_mem_projective_cone hx hy) := by
      rw [show (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (xA2 O x1 theta_mem_projective_cone hx hy)
          (xA2 O x1 theta_mem_projective_cone hx hy) (Y_eq_A O x1 theta_mem_projective_cone hx hy)
          (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) from rfl,
        show (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy)
          (xA2 O x1 theta_mem_projective_cone hx hy)
          (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendreWeierstrassCurve]; ring
    have key := double_deriv_and_legendre_equation d (xA2 O x1 theta_mem_projective_cone hx hy) (Y_eq_A O x1 theta_mem_projective_cone hx hy) (lA2 O x1 theta_mem_projective_cone hx hy)
      (Ring.inverse (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) _ _ _ (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw)
      (Ring.mul_inverse_cancel _ hTwo2) hdx hdy hdl (by rw [legendreDerivativeAt_eq]) hx2 hy2
    show d (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 = 2 * ((2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 =
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) ^ 2 +
          (1 + lA2 O x1 theta_mem_projective_cone hx hy) - (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy := by
      show (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) = _
      simp only [addX, legendreWeierstrassCurve]; ring
    have hCubeBound3 : (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2 =
        -((((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) *
          ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 - (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1) + (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2) := by
      rw [show (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY
          (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy) (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2
          (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
            Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) from rfl,
        show (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX
          (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
          (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - Y_eq_A O x1 theta_mem_projective_cone hx hy) *
            Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendreWeierstrassCurve]; ring
    have key := inverse_add_sub_error_bound d (xA2 O x1 theta_mem_projective_cone hx hy) (Y_eq_A O x1 theta_mem_projective_cone hx hy) (lA2 O x1 theta_mem_projective_cone hx hy) _ _ _
      ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) _ _ _ (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 hCubeBound3
    have hk : ((n + 1 + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) = ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L

open WeierstrassCurve.Affine

theorem torsion_derivation_of_unit_bounds (hY2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) : CyclicIsogenyBounds.L.TorsionRelationDerivation := by
  intro L _ _ _ relativeMass x1 theta_mem_projective_cone h N O hN hValEq hU hx hy
  obtain ⟨hvx, hSubOneUnit, hyv, hTwo2, hw, hl, hu⟩ :=
    LocalLegendreArithmetic.local_torsion_units_and_eval hY2 hdiff relativeMass x1 theta_mem_projective_cone h N O hN hValEq hU hx hy
  obtain ⟨d, hValIff, hdx, hdy⟩ := LocalLegendreArithmetic.exists_derivation_apply_eq_one2 O x1 theta_mem_projective_cone hx hy hw
  have hdl := LocalLegendreArithmetic.derivation_lA_eq_zero O x1 theta_mem_projective_cone hx hy d hw hdx hdy
  have hDiffMem := hdy
  rw [LocalLegendreArithmetic.legendreDerivativeAt_eq] at hDiffMem
  have hPeriod := LocalLegendreArithmetic.multipleCoords_deriv_and_equation O x1 theta_mem_projective_cone hx hy d hTwo2 hw hdx hDiffMem hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hFirst := LocalLegendreArithmetic.nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwo2 hw
  have hP4 : Point.some _ _ hFirst = Point.some x1 theta_mem_projective_cone h :=
    LocalLegendreArithmetic.point_congr (LocalLegendreArithmetic.evalToField_xA ..) (LocalLegendreArithmetic.evalToField_yA ..)
  obtain ⟨hi, hPi⟩ := LocalLegendreArithmetic.map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwo2 hFirst m
    (fun j hj hjm => hu j hj (by omega))
  have hNormAux : (m + 3) • Point.some x1 theta_mem_projective_cone h = 0 := hValEq ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 theta_mem_projective_cone h = -Point.some x1 theta_mem_projective_cone h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact hNormAux
  rw [hP4, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, CellSide, zero_mul, sub_zero] at hY
  have hh : hhMem O x1 theta_mem_projective_cone hx hy (m + 3) = (multipleCoords O x1 theta_mem_projective_cone hx hy (m + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy := rfl
  have hDerivAux : LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone := by
    rw [hh, map_sub, (hPeriod m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, LocalLegendreArithmetic.evalToField_yA, hY]
    push_cast; ring
  refine ⟨d, hValIff, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i hiBound3 upperScaleNN
    rcases i with _ | _ | j
    · omega
    · show d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * ((1 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * Y_eq_A O x1 theta_mem_projective_cone hx hy ∧
        d (Y_eq_A O x1 theta_mem_projective_cone hx hy) = ((1 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := hPeriod j (fun j' hj' hjPrimeNeJ => hu j' hj' (by omega))
      rw [LocalLegendreArithmetic.legendreDerivativeAt_eq]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (hhMem O x1 theta_mem_projective_cone hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, LocalLegendreArithmetic.evalToField_xA, sub_self]
    exact this
  · exact hDerivAux
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy (m + 3)))) = 1
    obtain ⟨hVSpec3, -⟩ := LocalLegendreArithmetic.valuation_two_eq_one2 O (m + 3) hU.1
    rw [hDerivAux, show -2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone = -(2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end CyclicIsogenyBounds.L
