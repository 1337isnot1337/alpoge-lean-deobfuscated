/- Reading edition
Assembles the arithmetic inputs, graded family, and compatible local generator data into
the positive quadrant estimate for pairs of section tuples with prescribed growth and
divisor conditions.
-/

import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem positive_quadrant_assembly : QuantitativeBoundOfInputs := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.hMoment3 ht
  have hp : ∀ (x : Place5 Ω F) (a : F), a ≠ 0 →
      HasMeanValue (fun b : NormalizedPlace L t => size2 (b.1 (x.val (a / x.uniformizer5 ^ x.order3 a)))) 0 :=
    fun x a ha => h.product _ (divide_uniformizer_power_unit k.saturated_of_lift_base x ha).2.2
  have e := HasMeanValue.le h
    ((HasMeanValue.sum2 h E.support fun x _ => ((hp x σ hσ.1).sub2 h (mean_compare_eq_neg_affine_height hF ht hs0 x)).const_mul2 h (E x)).add h
      (HasMeanValue.mul_const2 h ((poleDivisor Ω s).indexWeight : ℝ) ⟨hcs, rfl⟩))
    ((HasMeanValue.sum2 h (sectionDivisor Ω s σ).support fun x _ => ((hp x φ hφ).sub2 h (HasMeanValue.sum2 h Finset.univ fun j _ =>
      (mean_compare_eq_neg_affine_height hF ht (hs' j).1 x).const_mul2 h (m j))).const_mul2 h (sectionDivisor Ω s σ x)).add h
      ((mean_section_gauge_eq_coeff_degree k hN ht hs0 hσ.1 hσ.2.1).mul_const2 h ((∑ j, m j * (poleDivisor Ω (s' j)).indexWeight : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [intersectionValue, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
