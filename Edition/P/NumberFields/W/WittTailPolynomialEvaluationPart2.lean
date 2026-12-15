/- Reading edition
Cancels common Frobenius iterates over a perfect field and uses branch evaluation to
express the tail polynomial as a product of character series.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2
import P.CoordinateModels.S.SignedDigitExpansionsAndTailPolynomials
import P.CoordinateModels.F.FrobeniusDescentOfExponentials

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

namespace TailPolynomialEvaluation

private theorem map_iterate_frobenius_of_cast_eq_zero {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (iterateWittFrobenius p i ξ) = iterateWittFrobenius p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, iterateWittFrobenius, iterateWittFrobenius, GradedExponentials.iterate_frobenius_coeff2 hS,
    GradedExponentials.iterate_frobenius_coeff2 hS', map_pow, WittVector.map_coeff]

private theorem cancel_common_frobenius_iterates {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : iterateWittFrobenius p (a + e) ξ = iterateWittFrobenius p (b + e) η) :
    iterateWittFrobenius p a ξ = iterateWittFrobenius p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [iterateWittFrobenius, ← Function.iterate_add_apply, add_comm e] using h

end TailPolynomialEvaluation

open TailPolynomialEvaluation in
theorem tail_polynomial_evaluation (h : BranchSelectorEvaluation) : TailPolynomialEvaluation := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [tailWittPolynomial, map_prod, input_bound_double_exp, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (natCast_eq_zero_of_charP K), e, truncExp_stable_of_nilpotent hc.zero β.2 _ (hB.nil β _), CoordinateFamily.map,
    ← map_iterate_frobenius_of_cast_eq_zero _ (CharP.cast_eq_zero K p) (natCast_eq_zero_of_charP K)]
  congr 2
  refine cancel_common_frobenius_iterates (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
