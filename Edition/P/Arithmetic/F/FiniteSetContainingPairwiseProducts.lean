/- Reading edition
Constructs a finite set containing both given finite sets and every product of an element
from each set.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem exists_finset_containing_products : LogSizeAdditivityStep := by
  intro M _ A B
  refine ⟨A ∪ B ∪ Finset.image₂ (· * ·) A B, by intro a; simp +contextual, by intro a; simp +contextual,
    funext fun v => ?_⟩
  rw [Pi.add_apply, logSize, logSize, logSize, ← Real.log_mul (coe_size_pos _ _).ne' (coe_size_pos _ _).ne', ← NNReal.coe_mul]
  congr 2
  simp only [size, id, Finset.sup_union, Finset.sup_image₂_left, map_mul, NNReal.mul_sup, NNReal.sup_mul, mul_one,
    one_mul, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, sup_assoc]

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
