/- Reading edition
Expresses the subgroup product through the constant coefficient of its polynomial, proving
subfield membership and computing its valuation when all nonzero subgroup points have unit
x-coordinates.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.L.LegendreCurveIsogenyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C.Isogeny

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem eq_of_dim_and_order_eq (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    V.indicatorWeight l C = l * ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (l / xc T ^ 2) := by
  rw [V.indicatorWeight, finprod_mem_eq_finite_toFinset_prod _ (nonzeroPoints_finite l C)]

theorem kernelPoly_eq (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    Lower2 l C = ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (X - Polynomial.C (xc T)) := by
  rw [Lower2, finprod_mem_eq_finite_toFinset_prod _ (nonzeroPoints_finite l C)]

theorem subgroup_poly_coeff_zero_eq_prod (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    (Lower2 l C).coeff 0 = ∏ T ∈ (nonzeroPoints_finite l C).toFinset, (-xc T) := by
  rw [coeff_zero_eq_eval_zero, kernelPoly_eq, eval_prod]
  simp

theorem subgroup_product_eq_coeff_zero_ratio (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    V.indicatorWeight l C = l * (l ^ (nonzeroPoints_finite l C).toFinset.card / ((Lower2 l C).coeff 0) ^ 2) := by
  rw [eq_of_dim_and_order_eq, subgroup_poly_coeff_zero_eq_prod, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq SampleDomain] in
theorem addValuation_prod_eq_sum {ι : Type} (w : AddValuation SampleDomain (WithTop ℤ)) (s : Finset ι) (g : ι → SampleDomain) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end CyclicIsogenyBounds.C.Isogeny

namespace CyclicIsogenyBounds.C

open Polynomial CyclicIsogenyBounds.V.ShiftedXTranslationSums CyclicIsogenyBounds.C.Isogeny

theorem subgroup_product_mem_subfield : subgroupProductInSubfield := by
  intro SampleDomain _ _ _ l _ _ C _ _ K0 hl hKCondition
  rw [subgroup_product_eq_coeff_zero_ratio]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (hKCondition 0) _))

theorem subgroup_product_val_of_unit_x : subgroupProductValuation := by
  intro SampleDomain _ _ _ w l _ _ C _ hx
  rw [eq_of_dim_and_order_eq, joint_eq_iff, AddValuation.map_mul, addValuation_prod_eq_sum]
  have key : ∀ T ∈ (nonzeroPoints_finite l C).toFinset, w (l / xc T ^ 2) = w l := by
    intro T hT
    have h0 : w (xc T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end CyclicIsogenyBounds.C
