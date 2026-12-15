/- Reading edition
Relates a finite product of Witt character series to a product indexed by coordinate
levels with arguments shifted by the depth parameter.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies

theorem witt_character_shifted_product : PrefixCancellation := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero_of_le2 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, truncExp_zero_arg hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, negativePrefixProduct, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact truncExp_mul_neg hc (natCast_eq_zero_of_charP K) (h.nil β i) _

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
