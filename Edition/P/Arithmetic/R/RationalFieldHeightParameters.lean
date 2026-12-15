/- Reading edition
Verifies that the rational field’s discriminant parameter equals one and that nonzero
integers remain nonzero in its ring of integers.
-/

module
public import P.Arithmetic.R.RationalBinaryFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open NumberField

theorem rational_field_basic_facts : RationalFieldBasicFacts := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end ArithmeticCore.PolynomialValues2
