/- Reading edition
Constructs monomial orders from lexicographic orders on dual finite index types to verify
a valuation power relation for each rank.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem exists_lex_orders : LexOrdersStatement := by
  intro ρ
  refine ⟨⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)ᵒᵈ), fun i j => ?_⟩,
    ⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)), fun i j => ?_⟩⟩
  · exact (Finsupp.Lex.single_lt_iff (α := (Fin ρ)ᵒᵈ)
      (a := OrderDual.toDual j) (b := OrderDual.toDual i)).trans OrderDual.toDual_lt_toDual
  · change toLex (Finsupp.single i 1) < toLex (Finsupp.single j 1) ↔ j < i
    exact Finsupp.Lex.single_lt_iff

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
