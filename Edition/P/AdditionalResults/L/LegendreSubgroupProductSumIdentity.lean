/- Reading edition
Uses polynomial factorizations and derivative evaluations on a translated finite subgroup
to express a Legendre subgroup product as a sum of coordinate terms.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LegendrePointCoordinateIdentities
import P.AdditionalResults.L.LegendreSubgroupProductArithmetic

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.Isogeny

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

def dist2 (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (T : (CellSide l).toAffine.Point) :
    SampleDomain[X] :=
  ∏ T' ∈ (nonzeroPoints_finite l C).toFinset.erase T, (X - Polynomial.C (xc T'))

def two_pow_d_le_D (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (T : (CellSide l).toAffine.Point) :
    SampleDomain[X] :=
  ∏ T' ∈ ((nonzeroPoints_finite l C).toFinset.erase T).erase (-T), (X - Polynomial.C (xc T'))

def lowerUnit (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (a : SampleDomain) : SampleDomain :=
  a + ∑ T ∈ (nonzeroPoints_finite l C).toFinset,
    ((derivative (f l)).eval (xc T) / (a - xc T) + 2 * (f l).eval (xc T) / (a - xc T) ^ 2)

def wittFiltration (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (a : SampleDomain) : SampleDomain :=
  1 + ∑ T ∈ (nonzeroPoints_finite l C).toFinset,
    (-((derivative (f l)).eval (xc T) / (a - xc T) ^ 2) - 4 * (f l).eval (xc T) / (a - xc T) ^ 3)

def dominanceTransferBound (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] : SampleDomain[X] :=
  (X - Polynomial.C (lowerUnit l C 0)) * Lower2 l C +
    ∑ T ∈ (nonzeroPoints_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * dist2 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * two_pow_d_le_D l C T)

theorem eval_cubic_zero_of_neg_eq_self (l : SampleDomain) (T : (CellSide l).toAffine.Point) (h : -T = T) : (f l).eval (xc T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [xc, eval_legendre]
  · rw [Point.neg_some, Point.some.injEq, LegendreCoordinates.legendre_negY] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := LegendreCoordinates.exists_polynomial_simple_root l hxy
    rw [hy] at he
    simp only [xc, eval_legendre, alpha_vanishes_on_grade_two] at he ⊢
    linear_combination -he

theorem linear_mul_erase_eq_subgroup_poly (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    (T : (CellSide l).toAffine.Point) (hT : T ∈ (nonzeroPoints_finite l C).toFinset) :
    (X - Polynomial.C (xc T)) * dist2 l C T = Lower2 l C := by
  rw [dist2, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (xc T')) hT, Isogeny.kernelPoly_eq]

theorem sq_mul_erase_pair_eq_subgroup_poly (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    (T : (CellSide l).toAffine.Point) (hT : T ∈ (nonzeroPoints_finite l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (xc T)) ^ 2 * two_pow_d_le_D l C T = Lower2 l C := by
  have hm : -T ∈ (nonzeroPoints_finite l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [mem_nonzero_toFinset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (xc T'))) hm
  rw [← linear_mul_erase_eq_subgroup_poly l C T hT, dist2, ← e, two_pow_d_le_D, point_x_neg]
  ring

theorem clear_poles_and_derivatives (D D' u p1 cartanForm_map_one p2 complement_mul_add d e : SampleDomain) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * cartanForm_map_one = D')
    (hThreeLtFour : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * complement_mul_add = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * cartanForm_map_one + 2 * e * complement_mul_add = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have hqLower : cartanForm_map_one * u = u * cartanForm_map_one := by ring
  rcases hThreeLtFour with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have hTwoLe7 : complement_mul_add * u ^ 2 = u * cartanForm_map_one - p1 := by linear_combination h4 - 2 * hp2
    have flip_conjugate_holds : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have pairedWordEquiv : complement_mul_add = (u * cartanForm_map_one - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact hTwoLe7
    rw [flip_conjugate_holds, pairedWordEquiv]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem subgroup_poly_monic_natDegree (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    (Lower2 l C).Monic ∧ (Lower2 l C).natDegree = (nonzeroPoints_finite l C).toFinset.card := by
  rw [Isogeny.kernelPoly_eq]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem erased_products_natDegree_le (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    (T : (CellSide l).toAffine.Point) :
    (dist2 l C T).natDegree ≤ (nonzeroPoints_finite l C).toFinset.card ∧
      (two_pow_d_le_D l C T).natDegree ≤ (nonzeroPoints_finite l C).toFinset.card := by
  constructor
  · rw [dist2, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [two_pow_d_le_D, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem numerator_monic_natDegree (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    (dominanceTransferBound l C).Monic ∧ (dominanceTransferBound l C).natDegree = (nonzeroPoints_finite l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := subgroup_poly_monic_natDegree l C
  have hlead : ((X - Polynomial.C (lowerUnit l C 0)) * Lower2 l C).Monic := (monic_X_sub_C _).mul hm
  have hLogD : ((X - Polynomial.C (lowerUnit l C 0)) * Lower2 l C).natDegree =
      (nonzeroPoints_finite l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (nonzeroPoints_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * dist2 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * two_pow_d_le_D l C T)).natDegree ≤
        (nonzeroPoints_finite l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := erased_products_natDegree_le l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (nonzeroPoints_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * dist2 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * two_pow_d_le_D l C T)).degree <
        ((X - Polynomial.C (lowerUnit l C 0)) * Lower2 l C).degree := by
    apply degree_lt_degree
    rw [hLogD]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [dominanceTransferBound, natDegree_add_eq_left_of_degree_lt hlt, hLogD]

theorem eval_subgroup_poly_eq_prod (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (a : SampleDomain) :
    (Lower2 l C).eval a = ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (a - xc T) := by
  rw [Isogeny.kernelPoly_eq, eval_prod]
  simp

theorem eval_summand_and_derivative (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (a : SampleDomain)
    (T : (CellSide l).toAffine.Point) (hT : T ∈ (nonzeroPoints_finite l C).toFinset) (hu : a - xc T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (xc T)) * dist2 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * two_pow_d_le_D l C T).eval a =
      (Lower2 l C).eval a * ((derivative (f l)).eval (xc T) / (a - xc T) +
        2 * (f l).eval (xc T) / (a - xc T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (xc T)) * dist2 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * two_pow_d_le_D l C T)).eval a =
      (derivative (Lower2 l C)).eval a * ((derivative (f l)).eval (xc T) / (a - xc T) +
        2 * (f l).eval (xc T) / (a - xc T) ^ 2) +
      (Lower2 l C).eval a * (-((derivative (f l)).eval (xc T) / (a - xc T) ^ 2) -
        4 * (f l).eval (xc T) / (a - xc T) ^ 3) := by
  have e1 := linear_mul_erase_eq_subgroup_poly l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have hThreeLtFour : ((a - xc T) ^ 2 * (two_pow_d_le_D l C T).eval a = (Lower2 l C).eval a ∧
      2 * (a - xc T) * (two_pow_d_le_D l C T).eval a + (a - xc T) ^ 2 * (derivative (two_pow_d_le_D l C T)).eval a =
        (derivative (Lower2 l C)).eval a) ∨ (f l).eval (xc T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (eval_cubic_zero_of_neg_eq_self l T hn)
    · left
      have e2 := sq_mul_erase_pair_eq_subgroup_poly l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := clear_poles_and_derivatives _ _ _ _ _ _ _ ((derivative (f l)).eval (xc T)) ((f l).eval (xc T)) hu
    h1 h2 hThreeLtFour
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem eval_numerator_and_derivative (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (a : SampleDomain)
    (ha : ∀ T ∈ (nonzeroPoints_finite l C).toFinset, a - xc T ≠ 0) :
    (dominanceTransferBound l C).eval a = (Lower2 l C).eval a * (lowerUnit l C a - lowerUnit l C 0) ∧
      (derivative (dominanceTransferBound l C)).eval a =
        (derivative (Lower2 l C)).eval a * (lowerUnit l C a - lowerUnit l C 0) + (Lower2 l C).eval a * wittFiltration l C a := by
  have key := fun T hT => eval_summand_and_derivative l C a T hT (ha T hT)
  constructor
  · rw [dominanceTransferBound, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, lowerUnit]
    ring
  · rw [dominanceTransferBound, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, lowerUnit, wittFiltration, sub_zero, one_mul]
    ring

theorem neg_zero_x_point (l : SampleDomain) (hl : l ≠ 0) : -falseTaggedIndex l hl = falseTaggedIndex l hl := by
  rw [falseTaggedIndex, Point.neg_some, Point.some.injEq, LegendreCoordinates.legendre_negY]
  simp

theorem point_y_neg (l : SampleDomain) (P : (CellSide l).toAffine.Point) : V.hInvLogMulLe (-P) = -V.hInvLogMulLe P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.hInvLogMulLe (-(0 : (CellSide l).toAffine.Point)) = -V.hInvLogMulLe (0 : (CellSide l).toAffine.Point)
    rw [neg_zero]
    show (0 : SampleDomain) = -0
    simp
  · rw [Point.neg_some]
    simp [V.hInvLogMulLe, CellSide]

theorem neg_eq_self_of_y_eq_zero (l : SampleDomain) (P : (CellSide l).toAffine.Point) (h : V.hInvLogMulLe P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.hInvLogMulLe] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, LegendreCoordinates.legendre_negY]
    simp

theorem eq_or_eq_neg_of_x_eq3 (l : SampleDomain) (P Q : (CellSide l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : xc P = xc Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, theta_mem_projective_cone, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨scaled_C_zero_add_beta_le_C_zero_aux, y2, h2⟩
  · exact absurd rfl hQ
  simp only [xc] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem point_x_map_self (l : SampleDomain) (P : (CellSide l).toAffine.Point) : xc (V.quarterMin l SampleDomain P) = xc P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem point_y_map_self (l : SampleDomain) (P : (CellSide l).toAffine.Point) : V.hInvLogMulLe (V.quarterMin l SampleDomain P) = V.hInvLogMulLe P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem point_map_self_injective (l : SampleDomain) : Function.Injective (V.quarterMin l SampleDomain) := Point.map_injective _

theorem finsum_translated_y_eq_zero (l : SampleDomain) (hl : l ≠ 0) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (CellSide l).toAffine.Point), V.hInvLogMulLe (falseTaggedIndex l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (CellSide l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.hInvLogMulLe (falseTaggedIndex l hl + -T))
    (g := fun T => V.hInvLogMulLe (falseTaggedIndex l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.hInvLogMulLe (falseTaggedIndex l hl + -T) = -V.hInvLogMulLe (falseTaggedIndex l hl + T) := fun T => by
    rw [← point_y_neg, neg_add, neg_zero_x_point]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : SampleDomain) * ∑ T ∈ (Set.toFinite (C : Set (CellSide l).toAffine.Point)).toFinset,
      V.hInvLogMulLe (falseTaggedIndex l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem algebraMap_self_apply2 (x : SampleDomain) : algebraMap SampleDomain SampleDomain x = x := rfl

theorem translated_x_sum_and_derivative (l : SampleDomain) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    (he : falseTaggedIndex l hl ∉ C) (U : (CellSide l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (nonzeroPoints_finite l C).toFinset, xc (falseTaggedIndex l hl + U) - xc T ≠ 0) ∧
      lowerUnit l C (xc (falseTaggedIndex l hl + U)) =
        ∑ᶠ T ∈ (C : Set (CellSide l).toAffine.Point), xc (falseTaggedIndex l hl + T) -
          ∑ T ∈ (nonzeroPoints_finite l C).toFinset, xc T ∧
      (-U ≠ U → wittFiltration l C (xc (falseTaggedIndex l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.quarterMin l SampleDomain (falseTaggedIndex l hl + U) ≠ V.quarterMin l SampleDomain T := by
    intro T hT h
    apply he
    have h' := point_map_self_injective l h
    have : falseTaggedIndex l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := setupOfLogForms l C _ hSC
  have ha : ∀ T ∈ (nonzeroPoints_finite l C).toFinset, xc (falseTaggedIndex l hl + U) - xc T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [point_x_map_self, algebraMap_self_apply2] using this
  have hrep := evalPair_shiftedX l C (xc (V.quarterMin l SampleDomain (falseTaggedIndex l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.eval_homogeneous_eq_sum
  have hx := eval_shiftedX_eq_finsum l hl h1 C _ hSC
  have hy := V.shiftedX_derivative_translation_sum_proof SampleDomain l hl h1 C SampleDomain _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (CellSide l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (CellSide l).toAffine.Point), g (falseTaggedIndex l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (CellSide l).toAffine.Point), g (falseTaggedIndex l hl + T) := by
    intro M _ g
    have := finsum_translate l C U hU (fun P => g (falseTaggedIndex l hl + P))
    simpa [add_assoc] using this
  have hSAux2 : ∀ T, V.quarterMin l SampleDomain (falseTaggedIndex l hl + U) + V.quarterMin l SampleDomain T = V.quarterMin l SampleDomain (falseTaggedIndex l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [hSAux2, point_x_map_self, point_y_map_self, algebraMap_self_apply2] at ev hx hy
  rw [tr (fun P => xc P)] at hx
  rw [tr (fun P => V.hInvLogMulLe P), finsum_translated_y_eq_zero] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, lowerUnit]
  · intro hn
    have hy0 : V.hInvLogMulLe (falseTaggedIndex l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := neg_eq_self_of_y_eq_zero l _ h0
      rw [neg_add, neg_zero_x_point] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, wittFiltration]

theorem derivative_zero_mul_prod_eq_prod (l : SampleDomain) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (CellSide l).toAffine.Point)
    [Finite C] (he : falseTaggedIndex l hl ∉ C) :
    (∀ T ∈ (nonzeroPoints_finite l C).toFinset, 0 - xc T ≠ 0) ∧
    wittFiltration l C 0 * ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (0 - xc T) =
      ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (0 - xc (falseTaggedIndex l hl + T)) := by
  set squareSite := (Set.toFinite (C : Set (CellSide l).toAffine.Point)).toFinset with hSiteDef
  have hCf : ∀ U, U ∈ squareSite ↔ U ∈ C := by simp [squareSite]
  have hCs : squareSite.erase 0 = (nonzeroPoints_finite l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, mem_nonzero_toFinset, and_comm]
  have hx0 : xc (falseTaggedIndex l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, hNz2, -⟩ := translated_x_sum_and_derivative l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 hNz2
  obtain ⟨hMon, hdeg⟩ := numerator_monic_natDegree l C
  have hpn0 : dominanceTransferBound l C ≠ 0 := hMon.ne_zero
  set g : (CellSide l).toAffine.Point → SampleDomain := fun U => xc (falseTaggedIndex l hl + U) with hg
  have hNeZero : ∀ U ∈ C, falseTaggedIndex l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : squareSite.val.map g ≤ (dominanceTransferBound l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ topColumn ∈ C, a = g topColumn
    · obtain ⟨topColumn, hU3, rfl⟩ := hex
      obtain ⟨haU, hvU, hUnitAt⟩ := translated_x_sum_and_derivative l hl h1 C he topColumn hU3
      have hpe := eval_numerator_and_derivative l C (g topColumn) haU
      have hRoot5 : (dominanceTransferBound l C).IsRoot (g topColumn) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← hNz2, sub_self, mul_zero]
      have hsub : squareSite.filter (fun U => g topColumn = g U) ⊆ {topColumn, -topColumn} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_eq_neg_of_x_eq3 l _ _ (hNeZero U hU.1) (hNeZero topColumn hU3) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, neg_zero_x_point] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g topColumn = g U) squareSite.val).card ≤ ({topColumn, -topColumn} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -topColumn = topColumn
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr hRoot5)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have hDerivative : (derivative (dominanceTransferBound l C)).IsRoot (g topColumn) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← hNz2, sub_self, mul_zero, hUnitAt hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨hRoot5, hDerivative⟩)
    · have : Multiset.filter (fun U => a = g U) squareSite.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have hZeroMemSite : (0 : (CellSide l).toAffine.Point) ∈ squareSite := (hCf 0).mpr C.zero_mem
  have hSiteCard : squareSite.card = (nonzeroPoints_finite l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem hZeroMemSite]
    have := Finset.card_pos.mpr ⟨0, hZeroMemSite⟩
    omega
  have hroots : squareSite.val.map g = (dominanceTransferBound l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, hSiteCard, ← hdeg]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMon
    (by rw [← hroots, Multiset.card_map, Finset.card_val, hSiteCard, hdeg])
  rw [← hroots, Multiset.map_map] at hfac
  have hProdBound : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) squareSite.val).prod =
      X * ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ squareSite, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase squareSite (fun U => X - Polynomial.C (g U)) hZeroMemSite, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (eval_numerator_and_derivative l C 0 ha0).2
  rw [← hfac, hProdBound, sub_self, mul_zero, zero_add, eval_subgroup_poly_eq_prod] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end CyclicIsogenyBounds.C.Isogeny

namespace CyclicIsogenyBounds.C

open Polynomial CyclicIsogenyBounds.V.ShiftedXTranslationSums CyclicIsogenyBounds.C.Isogeny

theorem subgroup_product_eq_translated_sum : subgroupProductSumFormula := by
  intro SampleDomain _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := derivative_zero_mul_prod_eq_prod l hl h1 C he
  have hNonzero : ∀ T ∈ (nonzeroPoints_finite l C).toFinset, xc T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have hStarEq : ∀ T ∈ (nonzeroPoints_finite l C).toFinset, xc (T + falseTaggedIndex l hl) = l / xc T := by
    intro T hT
    rw [mem_nonzero_toFinset] at hT
    exact legendre_two_torsion_translation SampleDomain l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (0 - xc T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : wittFiltration l C 0 = ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (l / xc T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, hStarEq T hT]
    have := hNonzero T hT
    field_simp
    ring
  rw [Isogeny.eq_of_dim_and_order_eq, ← hw, wittFiltration, finsum_mem_eq_finite_toFinset_sum _ (nonzeroPoints_finite l C), joint_eq_iff]
  have key : ∀ T ∈ (nonzeroPoints_finite l C).toFinset,
      l * (-((derivative (f l)).eval (xc T) / (0 - xc T) ^ 2) - 4 * (f l).eval (xc T) / (0 - xc T) ^ 3) =
        l + (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl) + 3 * xc (T + falseTaggedIndex l hl) ^ 2) := by
    intro T hT
    rw [hStarEq T hT, eval_legendre, eval_derivative_legendre, alpha_vanishes_on_grade_two]
    have := hNonzero T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end CyclicIsogenyBounds.C
