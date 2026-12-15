/- Reading edition
Combines local torsion coordinates and a derivation of the torsion relation to construct a
parameter derivation and identify Taylor expansions of the five isogeny parameters.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.SubgroupCoordinateResultsAssembly
import P.AdditionalResults.L.LocalTorsionResultsFromUnitBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem localization_isLocalRing : IsLocalRing (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (hAbsBound4 O x1 theta_mem_projective_cone hx hy)))

theorem localization_isScalarTower : IsScalarTower O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (hAbsBound4 O x1 theta_mem_projective_cone hx hy)))

theorem localEval_algebraMap (q : MvPolynomial (Fin 2) O) :
    ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) q) = isScalar_eval O x1 theta_mem_projective_cone hx hy q :=
  IsLocalization.lift_eq _ _

theorem coe_localEval_xA : ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) : O) : L) = x1 := by
  rw [xA2, localEval_algebraMap, isScalar_eval, MvPolynomial.eval_X]; rfl

theorem coe_localEval_yA : ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (Y_eq_A O x1 theta_mem_projective_cone hx hy) : O) : L) = theta_mem_projective_cone := by
  rw [Y_eq_A, localEval_algebraMap, isScalar_eval, MvPolynomial.eval_X]; rfl

theorem isUnit_of_localEval_isUnit (u : LevelVector O x1 theta_mem_projective_cone hx hy) (hu : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy u)) : IsUnit u := by
  have := localization_isLocalRing O x1 theta_mem_projective_cone hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (LevelVector O x1 theta_mem_projective_cone hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (hAbsBound4 O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hAbsBound4 O x1 theta_mem_projective_cone hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, localEval_algebraMap]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem map_ringInverse_of_isUnit {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem isUnit_ringInverse2 {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem deriv_ringInverse {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def derivationTaylorHom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := CyclicIsogenyBounds.G.derivationTaylorSeries D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    simp only [← hΦ, map_add]

theorem taylorRingHom_apply {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : derivationTaylorHom D α b = CyclicIsogenyBounds.G.derivationTaylorSeries D α b := rfl

theorem legendreCubic_eval {R : Type*} [CommRing R] (l u : R) : (isFormula_satisfaction l).eval u = u * (u - 1) * (u - l) := by
  simp [isFormula_satisfaction]

theorem legendreCubic_derivative_eval {R : Type*} [CommRing R] (l u : R) :
    (derivative (isFormula_satisfaction l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [isFormula_satisfaction, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem legendre_f_eval {E : Type} [Field E] (l u : E) : (CyclicIsogenyBounds.f l).eval u = u * (u - 1) * (u - l) := by
  simp [CyclicIsogenyBounds.f]

theorem legendre_f_derivative_eval {E : Type} [Field E] (l u : E) :
    (derivative (CyclicIsogenyBounds.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [CyclicIsogenyBounds.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

section EllipticTorsion

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem map_localParameters_of_multiples {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hPeriod : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy))
          (α (Y_eq_A O x1 theta_mem_projective_cone hx hy)))
        (hi : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy)) (hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hLocU : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (h1 : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (Y_eq_A O x1 theta_mem_projective_cone hx hy)))
    (hValEq : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = isVector_sum_elim (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      xc (i • Point.some _ _ h1) = α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨hFirst, hi', he⟩ := hPeriod i hi.1 hi.2
    have heBound2 : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [heBound2]
    rfl
  have hC : nonzeroSubgroupPoints (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [nonzeroSubgroupPoints, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, hOrderBound⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hValEq] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hOrderBound
      · exact h0
    · rintro ⟨k, ⟨hKPos, hKLtN⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨hFirst, hi', he⟩ := hPeriod k hKPos hKLtN
      have heBound2 : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [heBound2]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ nonzeroSubgroupPoints (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, hValEq]; exact hi.2)
      (by rw [Set.mem_Iio, hValEq]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) = hStab2 (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, hStab2, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have hMapSumEq : α (∑ i ∈ Finset.Ioo 0 N, legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) = zilber_pink_main (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, zilber_pink_main, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivativeAt, legendreCubic_derivative_eval, legendre_f_derivative_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hMapEvalSum : α (∑ i ∈ Finset.Ioo 0 N, (2 * (isFormula_satisfaction (lA2 O x1 theta_mem_projective_cone hx hy)).eval (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 +
      (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)) = special_closure_of_analytic_curve (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, special_closure_of_analytic_curve, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivativeAt, legendreCubic_derivative_eval, legendre_f_derivative_eval, legendreCubic_eval, legendre_f_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((ord2 (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [ord2, Nat.card_zmultiples, hValEq]
  have hMapInvThree : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [map_ringInverse_of_isUnit α _ hu3, map_ofNat]
  have hInv27 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have hMapInvN : α (Ring.inverse (N : LevelVector O x1 theta_mem_projective_cone hx hy)) = (N : E)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ hLocU, map_natCast]
  have hInvNine : α (Ring.inverse (9 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : LevelVector O x1 theta_mem_projective_cone hx hy)).mul (hLocU.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hMapInvTwoMulNCube : α (Ring.inverse (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ (hu2.mul (hLocU.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hIL : α (Ring.inverse (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1))) = (2 * α (lA2 O x1 theta_mem_projective_cone hx hy) * (α (lA2 O x1 theta_mem_projective_cone hx hy) - 1))⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1))) = CyclicIsogenyBounds.a (α (lA2 O x1 theta_mem_projective_cone hx hy))
    rw [hIL, CyclicIsogenyBounds.a, one_div]
  · show α (((-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) *
        Ring.inverse (N : LevelVector O x1 theta_mem_projective_cone hx hy) + lA2 O x1 theta_mem_projective_cone hx hy) = CyclicIsogenyBounds.P (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, hMapInvThree, hsx, hMapInvN, CyclicIsogenyBounds.P, CyclicIsogenyBounds.p, hn, CyclicIsogenyBounds.alpha_vanishes_on_grade_two]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) ^ 2 - 3 * (lA2 O x1 theta_mem_projective_cone hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)) * Ring.inverse (9 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2)) =
        CyclicIsogenyBounds.Q (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, hInvNine, map_sub, map_mul, map_sub, map_mul, hMapSumEq, CyclicIsogenyBounds.Q, hn, CyclicIsogenyBounds.alpha_vanishes_on_grade_two]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * (lA2 O x1 theta_mem_projective_cone hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * ∑ i ∈ Finset.Ioo 0 N, legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (isFormula_satisfaction (lA2 O x1 theta_mem_projective_cone hx hy)).eval (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 +
            (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1))) *
        Ring.inverse (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 3)) = CyclicIsogenyBounds.R (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, hInv27, hMapInvThree, hMapInvTwoMulNCube, hMapSumEq, hMapEvalSum]
    rw [CyclicIsogenyBounds.R, hn, CyclicIsogenyBounds.alpha_vanishes_on_grade_two]
    ring

theorem map_localParameters_of_coords_eq {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hPeriod : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy))
          (α (Y_eq_A O x1 theta_mem_projective_cone hx hy)))
        (hi : (CellSide (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy)) (hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hLocU : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (l' x' y' : E) (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hxx : α (xA2 O x1 theta_mem_projective_cone hx hy) = x')
    (hYY : α (Y_eq_A O x1 theta_mem_projective_cone hx hy) = y') (h' : (CellSide l').toAffine.Nonsingular x' y')
    (hValEq : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = isVector_sum_elim l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx hYY
  exact map_localParameters_of_multiples O x1 theta_mem_projective_cone hx hy α N hN hPeriod hu3 hu2 hLocU hul h' hValEq i

end EllipticTorsion

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_aeval_of_intertwining {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem closure_variable_range_eq_top : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have imported_bound_spec : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => imported_bound_spec g

theorem exists_derivation_of_add_leibniz {E : Type} [CommRing E] (δ : E → E) (logHeight_add_le_add : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ logHeight_add_le_add
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, logHeight_add_le_add⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem exists_local_base_derivation : ∃ d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) d ∧
    d (xA2 O x1 theta_mem_projective_cone hx hy) = 0 ∧ d (Y_eq_A O x1 theta_mem_projective_cone hx hy) = 1 := by
  haveI := localization_isScalarTower O x1 theta_mem_projective_cone hx hy
  obtain ⟨D', hD', -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)
    (hAbsBound4 O x1 theta_mem_projective_cone hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, xA2, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, Y_eq_A, hD', MvPolynomial.pderiv_X]; simp

theorem local_derivation_taylor_expansion (N : ℕ) (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hMemO10 : KillsBaseRing (O := O) d)
    (hdl : d (lA2 O x1 theta_mem_projective_cone hx hy) = 0) (hDerivAux : IsUnit (d (hhMem O x1 theta_mem_projective_cone hx hy N)))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) (hTwo2 : IsUnit (2 * Y_eq_A O x1 theta_mem_projective_cone hx hy)) :
    ∃ weightBound : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) weightBound ∧
      weightBound (lA2 O x1 theta_mem_projective_cone hx hy) = 1 ∧ weightBound (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
  obtain ⟨e, hMemWitt, hex, hLoc5⟩ := exists_local_base_derivation O x1 theta_mem_projective_cone hx hy
  have hwEq : e (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have heAux : e (lA2 O x1 theta_mem_projective_cone hx hy) =
      -(2 * Y_eq_A O x1 theta_mem_projective_cone hx hy * Ring.inverse (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) := by
    rw [lA2, map_sub, hex, Derivation.leibniz, deriv_ringInverse e _ hw, hwEq, Derivation.leibniz_pow, hLoc5]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (lA2 O x1 theta_mem_projective_cone hx hy)) := by
    rw [heAux]; exact (hTwo2.mul (isUnit_ringInverse2 _ hw)).neg
  have hInvSmul2 : (Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e) (lA2 O x1 theta_mem_projective_cone hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e -
    ((Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e) (hhMem O x1 theta_mem_projective_cone hx hy N) * Ring.inverse (d (hhMem O x1 theta_mem_projective_cone hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, hMemWitt c, hMemO10 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hDerivAux, mul_one, sub_self]

end Main

theorem parameter_taylor_of_local_results (hStmtA : LocalTorsionCoordinates) (hStmtB : TorsionRelationDerivation) : TorsionParameterTaylorExpansion := by
  classical
  intro L _ _ _ relativeMass x1 theta_mem_projective_cone h N O h5 hValEq hU hx hy
  obtain ⟨hx', hy', -, -, hTwo2, -, hw, hLowerBound, hPeriod⟩ := hStmtA L relativeMass x1 theta_mem_projective_cone h N O h5 hValEq hU
  obtain ⟨d, hMemO10, -, -, hdl, -, hhNonneg2, -, hTorsionSpec⟩ := hStmtB L relativeMass x1 theta_mem_projective_cone h N O h5 hValEq hU hx hy
  have hdu : IsUnit (d (hhMem O x1 theta_mem_projective_cone hx hy N)) := isUnit_of_localEval_isUnit O x1 theta_mem_projective_cone hx hy _ hTorsionSpec
  refine ⟨local_derivation_taylor_expansion O x1 theta_mem_projective_cone hx hy N d hMemO10 hdl hdu hw hTwo2, ?_⟩
  intro weightBound hStandard hDEstimate2 hDEstimate Φ
  have hEstimate20 : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have hNatDegEq3 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : LevelVector O x1 theta_mem_projective_cone hx hy) := fun k hk => by
    have := hk.map (algebraMap O (LevelVector O x1 theta_mem_projective_cone hx hy)); rwa [map_natCast] at this
  have hUnitTwoN : IsUnit ((2 * N : ℕ) : O) := hEstimate20 _ (by push_cast; exact hU.1)
  have hUnitTwo : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at hUnitTwoN; exact isUnit_of_mul_isUnit_left hUnitTwoN
  have hUnitTwoNCast : IsUnit (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy)) := by
    have := hNatDegEq3 _ hUnitTwoN; push_cast at this; exact this
  have hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy) := isUnit_of_mul_isUnit_left hUnitTwoNCast
  have hLocU : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy) := isUnit_of_mul_isUnit_right hUnitTwoNCast
  have hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy) := by
    have := hNatDegEq3 3 (hEstimate20 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)) := by
    apply isUnit_of_localEval_isUnit
    have ha : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [hLowerBound]; exact hU.2.2.1)
    have hA7 : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [hLowerBound, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : LevelVector O x1 theta_mem_projective_cone hx hy) = ((2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (hUnitTwo.mul ha).mul hA7
  let α0 : LevelVector O x1 theta_mem_projective_cone hx hy →+* L := (algebraMap O L).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)
  let S : LevelVector O x1 theta_mem_projective_cone hx hy →+* PowerSeries L := derivationTaylorHom weightBound α0
  let α : LevelVector O x1 theta_mem_projective_cone hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have hPhiZero2 : Φ (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
    rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
      rw [hhNonneg2, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, hDEstimate, Function.iterate_fixed (map_zero weightBound), map_zero, smul_zero]
  have hPhiEq7 : Φ (lA2 O x1 theta_mem_projective_cone hx hy) = PowerSeries.C relativeMass + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 (lA2 O x1 theta_mem_projective_cone hx hy)) = _
    rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) = relativeMass from hLowerBound]
      simp
    · rw [Function.iterate_one, hDEstimate2, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hDEstimate2, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero weightBound), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have hLaurent2 := hPeriod (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := hLaurent2 1 (by omega) (by omega)
  have hAlphaTorsion : α (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
    rw [hS, hPhiZero2, map_zero]
  have hxFamily : α (multipleCoords O x1 theta_mem_projective_cone hx hy (N - 1)).1 = α (xA2 O x1 theta_mem_projective_cone hx hy) := by
    have := hAlphaTorsion; rw [hhMem, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨hLeAux2, hia, heProp⟩ := hLaurent2 (N - 1) (by omega) (by omega)
  have hSmulA : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := heProp.symm
  obtain ⟨h1b, hib, heAux2⟩ := hLaurent2 (N - 2) (by omega) (by omega)
  have hSmulB : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := heAux2.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have hNormAux : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 hxFamily with hyComb | hyComb
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [hSmulA]; simp only [Point.some.injEq]; exact ⟨hxFamily, hyComb⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, hSmulB] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [hSmulA, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨hxFamily, hyComb⟩
      rw [hsplit, e1, neg_add_cancel]
  have hOrderEq7 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨hNormAux, fun m hm hm0 => ?_⟩
    obtain ⟨hOneLeM3, hi, he⟩ := hLaurent2 m hm0 hm
    have heBound2 : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [heBound2]; exact Point.some_ne_zero _
  have hAlphaEval : ∀ i, α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) =
      isVector_sum_elim (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    map_localParameters_of_multiples O x1 theta_mem_projective_cone hx hy α N (by omega) hLaurent2 hu3 hu2 hLocU hul hT hOrderEq7
  have hAlphaZero2 : ∀ i, α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = isVector_sum_elim relativeMass (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    map_localParameters_of_coords_eq O x1 theta_mem_projective_cone hx hy α0 N (by omega) (hPeriod L α0) hu3 hu2 hLocU hul relativeMass x1 theta_mem_projective_cone hLowerBound
      (coe_localEval_xA O x1 theta_mem_projective_cone hx hy) (coe_localEval_yA O x1 theta_mem_projective_cone hx hy) h hValEq
  obtain ⟨D_one_pos, hD0⟩ := exists_derivation_of_add_leibniz (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @CyclicIsogenyBounds.G.unique_derivation_localization ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ D_one_pos
  have hDeltaPos : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have hConj4 := hDeltaPos
  have hDivMul4 : ∀ b, α (weightBound b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 (weightBound b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 b))
    rw [hConj4, (CyclicIsogenyBounds.G.taylor_hom_and_derivative _ L weightBound α0).2 b]
  have hLeftConstraint2 : α (lA2 O x1 theta_mem_projective_cone hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C relativeMass + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (lA2 O x1 theta_mem_projective_cone hx hy)) = _
    rw [hS, hPhiEq7]
  have hNonzero : ∀ c : L, α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [hLeftConstraint2] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have hAlphaNeZero : α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ 0 := by simpa using hNonzero 0
  have hAlphaNeOne : α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ 1 := by simpa using hNonzero 1
  have hDeltaSpec5 : δ (α (lA2 O x1 theta_mem_projective_cone hx hy)) = 1 := by
    rw [hLeftConstraint2, hConj4, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hOrderEq7]; omega)
  have hV3 := CyclicIsogenyBounds.V.subgroup_coordinate_derivation_proof (LaurentSeries L) (α (lA2 O x1 theta_mem_projective_cone hx hy)) hAlphaNeZero hAlphaNeOne
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ hDeltaSpec5
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i)) = _
    rw [(CyclicIsogenyBounds.G.taylor_hom_and_derivative _ L weightBound α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (weightBound (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i)) = α (MvPolynomial.aeval (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N k)) =
        isVector_sum_elim (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext hAlphaEval
    rw [hDivMul4, hAlphaEval, hV3 i, map_aeval_of_intertwining, hf2]
  refine ⟨hPhiZero2, hPhiEq7, hT, hOrderEq7, fun i => hAlphaEval i, fun i => ?_⟩
  have key := CyclicIsogenyBounds.G.taylor_uniqueness_on_generators (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ closure_variable_range_eq_top Ψ hgen (MvPolynomial.X i)
  have hPsiVar : Ψ (MvPolynomial.X i) = Φ (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← hPsiVar, key]
  unfold CyclicIsogenyBounds.G.derivationTaylorSeries
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (CyclicIsogenyBounds.G.derivationTaylorSeries weightBound α0 _) = _
  rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, map_aeval_of_intertwining]
  have hf : (fun k => α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N k)) = isVector_sum_elim relativeMass (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext hAlphaZero2
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L

theorem torsion_parameter_taylor_expansion : TorsionParameterTaylorExpansion := IsogenyParameterTaylor.parameter_taylor_of_local_results local_torsion_coordinates torsion_relation_derivation

end CyclicIsogenyBounds.L
