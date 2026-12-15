/- Reading edition
Shows that any finite set together with the given transcendental element lies in an
intermediate curve function field, deriving the atlas finiteness input from the base
assumptions.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem level_bound_holds2 : AtlasFinitenessInput := by
  intro hB L Ω K _ _ _ _ _ t x _ hx S
  have hM := hB.2.mean Ω K x hx
  obtain ⟨N, -, hS, -⟩ := hM.level FiniteIntermediateField.baseField9 (insert x S)
  have hC : IsCurveFunctionField Ω N.1 := (hM.slot_optional_label_card_le N).1
  refine ⟨N.1.restrictScalars Ω, hC, hS x (Finset.mem_insert_self x S), fun s hs => ?_⟩
  exact hS s (Finset.mem_insert_of_mem hs)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
